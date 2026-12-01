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
# Shared Narayana Library Verification Part 9 (states 4500..4999)
-/

@[expose] public section

namespace XYXAvoid

section NarP09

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 0 0 0 0 [0,6,3])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 6)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 595 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1)) (BP 2 (DN (SW 287 0 1 0 0 [0,2,4])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DN (SW 743 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 42 1 0 0 0 [6,4])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 42 1 0 0 0 [6,4])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 5)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,2])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl0_ok : checkNarSlice certNarTbl 4500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 1) (BP 2 (DG 6 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DG 2 1)))))))) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DR 6) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6)) (BS 2 (BP 2 (DR 6) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 402 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 188 0 0 0 0 [0,4,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 4502 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5]))) (DL 6)) (BS 2 (BP 2 (DR 6) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DL 6)) (BS 2 (BP 2 (DR 6) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DL 6))) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 207 0 0 0 0 [0,3,1,2]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 3) (BP 0 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 53 0 0 0 0 [0,2]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 4505 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 4497 0 2 1 0 [0,1,3,2,6,4,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 6 0) (DN (SW 733 0 2 0 0 [4,2,5,6]))) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 4496 0 2 1 0 [0,1,3,2,6,5,4]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 5 0)) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4497 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 733 0 2 0 0 [4,2,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 0))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4496 0 2 1 0 [0,1,3,2,6,5,4])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 4507 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 3 1)) (BP 2 (DN (SW 433 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 178 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 4150 1 2 0 0 [3,4,5,6,0,1,2]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4150 1 2 0 0 [3,4,5,6,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 4) (DN (SW 4398 1 2 0 0 [3,4,6,5,0,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 4) (DN (SW 3209 1 2 0 0 [3,4,6,5,0,1]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 105 2 0 0 0 [1,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 4511 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4398 1 2 0 0 [3,4,6,5,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3209 1 2 0 0 [3,4,6,5,0,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 2 0 0 0 [1,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4398 2 1 0 0 [6,3,5,4,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3209 2 1 0 0 [6,3,5,4,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4398 1 2 0 0 [3,4,6,5,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3209 1 2 0 0 [3,4,6,5,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 2 0 0 0 [1,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 4497 0 2 1 0 [0,1,3,2,6,4,5]))) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 733 0 2 0 0 [4,2,5,6]))) (DG 3 0)))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 4515 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 4496 0 2 1 0 [0,1,3,2,6,5,4]))) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DG 6 0) (DG 5 0)) (DG 3 0)))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4497 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 733 0 2 0 0 [4,2,5,6])) (DG 3 1)) (DG 3 0)))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4496 0 2 1 0 [0,1,3,2,6,5,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 1000 2 0 0 0 [4,4,6,5,0]))) (DG 5 1)) (DG 3 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 203 0 0 0 0 [4,4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 1000 2 0 0 0 [4,4,6,5,0]))) (DG 5 1)) (DG 3 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (SB (SW 203 0 0 0 0 [4,4,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 4519 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 4) (DN (SW 4398 1 2 0 0 [3,4,6,5,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,3,5])) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4398 1 2 0 0 [3,4,6,5,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,3,5])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4398 2 1 0 0 [6,3,5,4,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3707 2 1 0 0 [6,3,5,4,0,2,1]))) (DG 2 0))) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4398 1 2 0 0 [3,4,6,5,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,3,5])) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 4524 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3087 1 2 0 0 [1,2,3,6,4,0]))))) (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3389 1 0 2 0 [3,4,1,2,6,5])) (DN (SW 2596 1 0 2 0 [3,4,2,6,5]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))))))) (SB (SW 203 0 0 0 0 [0,0,5,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4466 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 1542 0 1 0 0 [0,5,2,1,6,4])))))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4467 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1559 0 1 0 0 [5,2,1,6,3,4])) (DG 4 0)) (DG 1 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2596 2 0 1 0 [4,5,1,3,2])) (DG 3 1))) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl8_ok : checkNarSlice certNarTbl 4529 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4468 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1560 0 1 0 0 [5,2,1,6,3,4]))) (DG 1 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1560 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4472 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3154 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1)) (BP 2 (DN (SW 2468 0 1 2 0 [0,2,4,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3155 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 4534 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3156 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 6 0)) (BP 2 (DG 5 1) (DN (SW 1090 0 1 0 0 [0,1,2,3,4])))) (DR 3)) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 6 0)))) (DG 2 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 1389 0 1 0 0 [5,0,1,2,3,4])) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1090 0 1 0 0 [0,1,2,3,4])) (DG 6 0)) (DL 5))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (SB (SW 1389 0 1 0 0 [5,0,1,2,3,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])))
]
private theorem sl10_ok : checkNarSlice certNarTbl 4538 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 0) (DG 6 0)) (BP 2 (DG 5 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 0) (DN (SW 1090 0 1 0 0 [0,1,2,3,4]))) (DL 5))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1389 0 1 0 0 [5,0,1,2,3,4]))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 4396 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DR 4) (DN (SW 3208 0 1 2 0 [0,1,2,4,5,6]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (SB (SW 105 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 2) (DF 1) (SB (SW 105 2 0 0 0 [2,3,5])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3208 0 1 2 0 [0,1,2,4,5,6])) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 159 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 5) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 4542 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 4) (DN (SW 4396 0 1 2 0 [0,1,2,3,4,5,6]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 2 0 0 0 [2,3,5])) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [2,3,5])) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4399 0 1 2 0 [0,1,2,3,4,5,6])) (DN (SW 3210 0 1 2 0 [0,1,2,3,4,6])))) (DG 2 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (SB (SW 159 1 0 0 0 [5,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4399 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 2 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [5,1,2])) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4399 0 1 2 0 [0,1,2,3,4,5,6])) (DN (SW 3210 0 1 2 0 [0,1,2,3,4,6]))))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (SB (SW 105 1 0 0 0 [5,1,2])) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 105 1 0 0 0 [5,1,2])) (DF 3))
]
private theorem sl12_ok : checkNarSlice certNarTbl 4546 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4399 0 1 2 0 [0,1,2,3,4,5,6]))))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 1 0 0 0 [5,1,2])) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 0 2 0 0 [0,3,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1107 0 2 0 0 [0,1,3,5,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3217 2 0 1 0 [4,5,6,0,1,3])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 404 0 1 0 0 [0,1,2])) (DN (SW 404 0 1 0 0 [0,1,2]))) (DG 3 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 30 2 0 0 0 [2,3])) (DF 1) (DF 1) (SB (SW 30 2 0 0 0 [2,3])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 218 0 2 0 0 [1,5]))) (BP 2 (DG 3 1) (DG 6 0))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 4551 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [6,5,1])) (DN (SW 280 0 1 0 0 [0,2,3]))) (DG 4 0)) (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [6,5,1])) (DN (SW 407 0 1 0 0 [0,2,3]))) (DG 4 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [6,5,1])) (DN (SW 280 0 1 0 0 [0,2,3]))) (DG 4 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,3])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,6])) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 2 1 0 0 [6,5,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 469 2 1 0 0 [6,5,3])) (DG 4 1)) (DG 2 0))) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1))
]
private theorem sl14_ok : checkNarSlice certNarTbl 4556 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 404 1 0 0 0 [2,3,1]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 461 2 0 0 0 [6,5,1]))) (DG 4 0))) (DL 2)) (DG 1 0)) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 4 1) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4409 2 0 1 0 [3,6,4,5,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (SB (SW 30 2 0 0 0 [2,3])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4409 2 0 1 0 [3,6,4,5,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (SB (SW 30 2 0 0 0 [2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4406 2 0 1 0 [3,6,4,5,0,1,2])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 751 2 1 0 0 [3,6,5,2])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 99 2 0 0 0 [3,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl15_ok : checkNarSlice certNarTbl 4560 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 2 0 0 0 [5,6,1])) (DG 3 1)) (DL 5)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,4])) (DG 3 1)) (DL 5))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 383 0 2 0 0 [0,1,3])) (DN (SW 737 0 2 0 0 [0,1,3,6]))) (BP 2 (DN (SW 735 0 2 0 0 [0,1,3,6])) (DN (SW 752 0 2 0 0 [0,1,3,6])))) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 99 0 0 0 0 [0,6,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3208 0 1 2 0 [0,1,2,4,5,6])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 159 2 0 0 0 [2,3,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [2,3,5])) (DF 1) (DF 1))
]
private theorem sl16_ok : checkNarSlice certNarTbl 4564 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4399 0 1 2 0 [0,1,2,3,4,5,6])) (DN (SW 3210 0 1 2 0 [0,1,2,3,4,6])))) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 4 1)) (DG 2 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (SB (SW 159 1 0 0 0 [5,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4399 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 4 1)) (DG 2 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 1 0 0 0 [5,1,2])) (DF 3) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1996 0 1 2 0 [2,5,6])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 6 1) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 30 0 0 0 0 [5,0])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1998 0 1 2 0 [2,5,6])) (DG 3 1)) (BP 2 (DN (SW 1997 0 1 2 0 [2,5,6])) (DG 3 1))) (BS 2 (DG 6 1) (DG 6 1))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (SB (SW 30 0 0 0 0 [5,0])) (DF 3) (DF 3) (SB (SW 30 0 0 0 0 [5,0])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl17_ok : checkNarSlice certNarTbl 4568 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 700 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (SB (SW 30 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 700 0 1 0 0 [0,1,2,4]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 30 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DR 4) (DN (SW 1132 2 1 0 0 [4,6,5,3,2]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 121 2 0 0 0 [2,3,5])) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1132 1 2 0 0 [1,2,3,5,6]))))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 125 1 0 0 0 [5,1,2])) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 779 1 2 0 0 [1,2,3,5])) (DG 3 1)))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (SB (SW 125 1 0 0 0 [5,1,2])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl18_ok : checkNarSlice certNarTbl 4572 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4562 0 1 2 0 [0,1,2,3,4,5,6]))) (DL 3)) (DG 1 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 2 0 0 0 [2,3])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3299 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4553 0 2 1 0 [0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4552 0 2 1 0 [0,1,3,2,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DL 3)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4561 0 1 2 0 [0,1,2,3,4,5,6]))) (DL 3)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 1) (DL 3)) (DG 1 1)))) (DL 0))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 2) (DF 1) (SB (SW 2 2 0 0 0 [2,3])) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl19_ok : checkNarSlice certNarTbl 4577 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1132 0 1 0 0 [0,1,2,4,5]))))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3303 0 2 1 0 [0,2,1,5,6,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3304 0 1 2 0 [0,1,2,3,4,5]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3305 0 1 2 0 [0,1,2,3,4,5]))) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [4,0])) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4572 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [4,0])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 4582 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4573 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 0 0 0 0 [4,0])) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 483 1 0 0 0 [4,3,0])) (DG 6 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 462 1 0 0 0 [4,3,1]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1003 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 784 1 2 0 0 [3,4,5,6])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [5,3]))) (BP 1 (DG 1 1) (DG 3 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 462 1 0 0 0 [4,3,1])) (DN (SW 462 1 0 0 0 [4,3,1]))))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 5) (DF 6) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 4587 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 462 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [6,4]))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 485 1 0 0 0 [4,3,1])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [6,4])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DG 5 1))) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DG 5 0) (DG 4 1))) (DG 3 0)) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 463 1 0 0 0 [4,3,1]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1003 1 2 0 0 [0,3,4,1,5])) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 4592 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 460 2 1 0 0 [6,5,4])) (DN (SW 487 1 0 0 0 [4,3,1])))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 39 1 0 0 0 [0,3])) (DN (SW 39 1 0 0 0 [0,3])))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 487 1 0 0 0 [4,3,1])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [6,4])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 39 1 0 0 0 [0,3])) (DR 1))) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 455 2 0 0 0 [6,5,0])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DG 0 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 455 1 0 0 0 [4,3,0])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 4596 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3335 2 0 1 0 [6,4,5,0,1,3]))) (BP 2 (DG 2 1) (DG 6 0))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3315 2 0 1 0 [6,4,5,0,1,3])))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 465 1 0 0 0 [4,3,0]))) (DG 5 1))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2566 1 2 0 0 [4,5,3,6,0])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 55 0 0 0 0 [3,0])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2577 1 2 0 0 [4,5,3,6,0])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 4600 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (SB (SW 266 1 0 0 0 [5,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [4,5,6])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DG 3 0)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 3 0) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 466 1 2 0 0 [3,4,5])) (DN (SW 455 0 2 0 0 [0,2,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 49 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl25_ok : checkNarSlice certNarTbl 4605 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 467 1 2 0 0 [3,4,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (DN (SW 42 1 0 0 0 [6,3])) (DG 4 0))) (DG 2 0)) (DL 5)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3343 0 1 2 0 [0,1,2,4,5,6]))))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 782 0 1 0 0 [0,1,3,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 463 1 0 0 0 [4,3,1]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 460 0 1 0 0 [0,1,4])) (DN (SW 460 0 1 0 0 [0,1,4])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 460 2 1 0 0 [6,5,4])) (DN (SW 487 1 0 0 0 [4,3,1])))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 4609 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 2548 1 2 0 0 [4,5,3,6,0]))) (BP 2 (DG 6 0) (DG 6 0)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DN (SW 2549 1 0 2 0 [4,3,5,0,6]))))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2549 1 0 2 0 [4,3,5,0,6])) (DG 2 1)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 466 0 2 0 0 [0,2,5])) (DN (SW 469 0 2 0 0 [0,2,6]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (SB (SW 49 0 0 0 0 [5,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3381 0 2 1 0 [2,1,5,6,3,4])) (DG 4 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 46 0 0 0 0 [3,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl27_ok : checkNarSlice certNarTbl 4613 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [0,2,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,6])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 486 2 0 0 0 [6,5,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DN (SW 2565 1 0 2 0 [4,3,5,0,6]))))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2)) (SB (SW 154 0 0 0 0 [3,1,0])) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DG 2 1)))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 53 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 2565 1 2 0 0 [4,5,3,6,0]))) (BP 2 (DG 6 0) (DG 6 0)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 3 0) (DG 3 0))))) (DF 0) (DF 0) (SB (SW 56 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl28_ok : checkNarSlice certNarTbl 4618 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DN (SW 2568 1 0 2 0 [4,3,5,0,6]))))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2568 1 0 2 0 [4,3,5,0,6])) (DG 2 1)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DL 5) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (DL 3) (BP 2 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DN (SW 2549 0 1 2 0 [0,1,2,4,6]))))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 6) (DF 2) (DF 2) (DF 6) (DF 5) (DF 6) (DF 2)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (SB (SW 59 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,3])))
]
private theorem sl29_ok : checkNarSlice certNarTbl 4622 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 784 0 1 0 0 [0,1,3,4]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 1003 0 2 0 0 [3,0,2,4,5])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 784 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DN (SW 38 0 0 0 0 [6,0])) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DN (SW 38 0 0 0 0 [3,0])) (DG 2 1)) (DG 2 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 784 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DN (SW 38 0 0 0 0 [6,0])) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DN (SW 38 0 0 0 0 [3,0])) (DG 2 1)) (DG 2 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 4626 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 6 0) (DN (SW 2568 0 1 2 0 [0,1,2,4,6]))))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 6) (DF 2) (DF 2) (DF 6) (DF 5) (DF 6) (DF 2)) (DF 5) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (SB (SW 173 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3321 0 1 2 0 [0,1,2,3,5,6])))) (DG 3 0)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2562 0 1 2 0 [0,1,2,3,6]))))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3324 0 1 2 0 [0,1,2,4,5,6]))))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 476 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4614 0 1 2 0 [0,1,2,3,4,5,6])) (DG 6 0))) (DG 4 0)) (DG 1 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 44 1 0 0 0 [0,3])) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl31_ok : checkNarSlice certNarTbl 4629 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2574 0 1 2 0 [0,1,2,3,6]))))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4615 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 4 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3339 0 1 2 0 [0,1,2,4,5,6]))))))) (BP 0 (DG 0 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4621 0 1 2 0 [0,1,2,3,4,5,6])) (DG 6 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 56 1 0 0 0 [0,3])) (DG 5 0)) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4622 0 1 2 0 [0,1,2,3,4,5,6])) (DG 6 0))) (DG 4 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 4634 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4623 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 4 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 788 0 1 0 0 [0,1,3,4])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 167 0 0 0 0 [6,2,0])) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0)))) (DF 2) (DF 5) (DF 5)) (DF 4) (DF 5) (DF 4) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 167 0 0 0 0 [3,1,0])) (DR 4)) (DG 2 0)) (DG 0 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4))) (DF 1) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 56 1 0 0 0 [0,3])) (DG 4 1)) (DL 1)) (DG 3 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5250 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 51 1 0 0 0 [3,5])) (DF 5)) (DF 2) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 4639 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2081 1 0 2 0 [5,6,7])) (DG 3 1)) (BP 2 (DN (SW 2227 1 2 0 0 [6,5,7,2])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2216 0 1 2 0 [2,3,5,6])) (DG 3 1)) (BP 2 (DN (SW 3554 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 1151 0 1 0 0 [0,7,1,3,2,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1150 2 0 0 0 [5,5,6,4,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 375 1 2 0 0 [0,4,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2605 1 0 2 0 [5,6,2,3,7])) (DG 6 1))) (DR 4))) (DG 1 0)))) (DF 3) (SB (SW 1032 1 0 0 0 [4,6,7,7,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (SB (SW 1790 0 2 0 0 [4,4,1,2,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1412 1 2 0 0 [2,0,3,4,1,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 241 0 2 0 0 [0,3,7]))) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 70 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 4642 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 659 1 0 0 0 [3,4,2,1])) (DG 6 0)) (DG 6 1)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 220 2 1 0 0 [7,6])) (DG 6 0)) (DG 6 1)) (DG 2 1))) (DG 1 0)))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (SB (SW 70 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (SB (SW 70 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2351 1 0 2 0 [4,5,2,6,7])) (DG 6 0)) (DG 3 0)) (DR 4)) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2351 1 0 2 0 [3,4,2,6,7])) (DG 6 0)) (DG 5 1)) (DR 3)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 403 1 0 0 0 [6,4,5])) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 2 1 0 0 [5,7,3])) (DR 5)) (DG 6 1)) (DR 3)) (DG 2 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 403 1 0 0 0 [6,4,5])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 4645 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,7])) (DG 5 1)) (DG 6 1)) (DR 3)) (DG 2 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 437 0 1 0 0 [6,2,5])) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DN (SW 5248 0 2 1 0 [0,2,1,5,7,6,3,4])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 2) (DF 0)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DN (SW 3466 2 0 1 0 [4,7,5,6,0,2,1])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 3 1)) (BP 2 (DG 2 1) (DG 3 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 3 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 3 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 3 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 2) (DF 0)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2))
]
private theorem sl36_ok : checkNarSlice certNarTbl 4649 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4682 2 0 1 0 [5,6,7,0,2,1,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 344 0 1 0 0 [5,1,6])) (DG 1 1)) (DL 6)) (BS 1 (DG 1 0) (DL 6))) (DL 5)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5276 2 0 1 0 [4,7,5,6,0,2,1,3])) (DG 7 0)) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5247 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (DN (SW 845 1 0 0 0 [7,7,3,6,2])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl37_ok : checkNarSlice certNarTbl 4652 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 300 1 0 0 0 [3,5,4])) (DG 2 1)) (DG 6 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DG 2 1)) (DG 6 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 6 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 87 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 300 1 0 0 0 [2,4,3])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (DG 5 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 87 1 0 0 0 [2,7,4])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4785 2 0 1 0 [5,6,7,0,2,1,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,6,7,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4780 0 2 1 0 [0,2,1,5,6,7,3,4])) (DG 4 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (SB (SW 1539 0 2 0 0 [3,3,1,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 2) (DF 2) (SB (SW 1596 0 1 0 0 [0,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1560 1 2 0 0 [0,2,3,1,6,5])) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 4655 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2015 0 1 2 0 [1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2236 1 2 0 0 [5,4,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3383 0 1 2 0 [1,2,4,5,6,7])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3800 1 0 2 0 [3,4,5,1,2,7,6])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (SB (SW 344 1 2 0 0 [0,4,1])) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 657 0 2 0 0 [0,2,6,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 541 0 2 0 0 [0,3,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 4658 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3562 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2666 1 2 0 0 [3,5,4,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3561 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2665 1 2 0 0 [3,5,4,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1561 1 2 0 0 [0,3,4,1,6,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 4) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 659 0 1 0 0 [0,1,3,4])) (DG 2 1)) (BP 2 (DN (SW 659 0 1 0 0 [0,1,3,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 242 0 1 0 0 [0,1,4])) (DG 2 1)) (BP 2 (DN (SW 242 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1565 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1565 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl40_ok : checkNarSlice certNarTbl 4660 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 300 1 0 0 0 [1,3,2]))) (DG 4 0)) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 2 0))) (BS 1 (DG 2 1) (BP 1 (BS 2 (DG 6 1) (DG 4 0)) (DG 2 0)))) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (BS 1 (DG 2 1) (BP 1 (DG 2 0) (DG 2 0)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (SB (SW 92 1 0 0 0 [1,6,3])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 2 0)) (DL 1))) (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DG 7 0)) (BP 2 (DG 4 1) (DN (SW 1413 1 2 0 0 [1,3,4,5,6,7]))))) (DL 1))))) (DF 1) (DF 1) (SB (SW 24 2 0 0 0 [2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 1) (BP 0 (DR 1) (BS 2 (BP 2 (DR 2) (DG 5 0)) (BP 2 (DR 2) (DN (SW 71 2 0 0 0 [2,3,4]))))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 7)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 6) (DN (SW 2618 0 1 2 0 [0,1,2,3,5,7]))))))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 2617 0 2 1 0 [0,1,3,2,6,5]))) (DG 3 0))))))) (SB (SW 1602 0 1 0 0 [0,6,1,3,2,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 4662 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4642 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DN (SW 1151 0 1 0 0 [0,7,1,3,2,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 2 (BP 2 (DR 5) (DN (SW 1150 2 0 0 0 [5,5,6,4,1,2]))) (DG 3 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2574 0 1 2 0 [1,2,3,4,7]))))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 203 2 0 0 0 [1,1,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3872 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 91 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 91 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 91 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 4666 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3874 0 1 2 0 [0,1,2,3,5,6,7])) (DR 6)) (DG 7 1))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 6) (DF 7) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1349 0 1 0 0 [0,6,1,2,3,5]))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)))))) (DF 6) (DF 6) (DF 6)) (SB (SW 91 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3875 0 1 2 0 [0,1,2,3,5,6,7])) (DR 6)) (DG 7 1))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (SB (SW 91 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 3873 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 7 1))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 1600 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 91 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 4669 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 3876 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 6 1))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 1600 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (SB (SW 91 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3873 0 1 2 0 [0,1,2,3,4,6,7]))) (DG 5 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 247 1 0 0 0 [3,5,6])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 247 0 2 0 0 [0,2,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 247 2 1 0 0 [4,5,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3799 1 0 2 0 [3,4,5,0,1,2,6]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2792 1 0 2 0 [3,4,5,0,2,6]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (SB (SW 91 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 226 2 0 0 0 [4,2,1])) (DF 1) (DF 3) (DF 1) (SB (SW 803 0 2 0 0 [0,3,2,5,4])) (DF 1) (DF 1) (DF 3)) (SB (SW 91 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 4672 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2068 1 2 0 0 [5,4,2]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (SB (SW 12 1 0 0 0 [6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2068 1 2 0 0 [5,4,2]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (SB (SW 12 1 0 0 0 [6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2717 1 0 2 0 [3,4,5,0,2,6]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2718 1 0 2 0 [3,4,5,0,2,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2691 1 2 0 0 [3,4,5,6,0,1]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl45_ok : checkNarSlice certNarTbl 4675 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3888 0 2 1 0 [0,2,1,6,7,3,4]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 803 0 2 0 0 [0,3,2,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 262 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3383 0 1 2 0 [1,2,4,5,6,7])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 26 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2024 0 1 2 0 [1,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3383 0 1 2 0 [1,2,4,5,6,7])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 344 1 2 0 0 [0,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3892 0 1 2 0 [0,1,2,3,5,6,7])))) (DR 3)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DR 3)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 49 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (SB (SW 91 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl46_ok : checkNarSlice certNarTbl 4680 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 288 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1118 1 2 0 0 [3,4,5,6,7])) (DG 7 0))) (DG 4 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (SB (SW 1842 1 2 0 0 [0,2,3,4,1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 2628 0 1 2 0 [0,1,2,4,5,6]))) (DG 2 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (SB (SW 213 2 1 0 0 [1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 288 0 1 0 0 [0,1,3])) (DG 6 0))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 1118 1 2 0 0 [2,3,4,5,7])) (DG 7 0))) (DG 3 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 50 1 0 0 0 [0,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 4) (SB (SW 808 0 1 0 0 [0,5,2,4,3])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 7) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3481 0 1 2 0 [0,1,2,3,4,6,7])) (DN (SW 2607 0 1 2 0 [1,2,4,6,7]))) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 773 0 1 0 0 [5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 4684 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1360 2 1 0 0 [5,7,6,3,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 813 0 2 0 0 [0,1,2,3,4])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 183 2 0 0 0 [4,1,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 1360 1 2 0 0 [2,3,4,5,5,7]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 3 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 2 0 0 0 [3,2])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5159 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 813 0 1 0 0 [0,2,1,3,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 183 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 183 2 0 0 0 [4,3,3,5])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 301 0 2 0 0 [0,2,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 1483 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))
]
private theorem sl48_ok : checkNarSlice certNarTbl 4688 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 1360 1 2 0 0 [1,3,4,5,5,7]))) (DG 4 0)) (DR 1)) (DG 2 1))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DR 1)) (DG 2 1))))) (SB (SW 835 1 2 0 0 [0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 2 2 0 0 0 [3,2])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3905 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1085 1 2 0 0 [0,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3909 0 2 1 0 [0,1,3,6,7,4,5]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 237 0 2 0 0 [0,2,4])) (DF 4) (DF 4) (DF 4)) (SB (SW 828 0 1 0 0 [0,3,2,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 163 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 4692 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 714 1 2 0 0 [3,4,5,6]))) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 80 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (SB (SW 237 0 2 0 0 [0,2,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 247 2 1 0 0 [4,5,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 3910 0 1 2 0 [0,1,2,3,4,5,6])) (DR 5))) (DG 3 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (DR 0)))) (DF 4) (SB (SW 80 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 3) (SB (SW 49 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (SB (SW 50 2 0 0 0 [3,4])) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 3912 0 1 2 0 [0,1,2,3,4,5,6])))) (DG 3 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (BP 1 (DG 2 1) (DG 3 0))) (DR 0)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 7) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 293 0 1 0 0 [0,2,4]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 360 2 0 0 0 [4,5,2])) (DF 2) (DF 4) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 80 0 0 0 0 [0,6,1]))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 4695 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 496 0 1 0 0 [1,2,4]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0))) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 80 0 0 0 0 [0,6,1]))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 360 2 0 0 0 [4,6,2])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 496 0 1 0 0 [1,2,4]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0))) (DR 0)))) (SB (SW 1163 0 1 0 0 [0,6,3,2,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 629 2 0 0 0 [5,4,6,2])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 682 2 1 0 0 [4,1,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1)) (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 5 1)) (BP 2 (DG 7 0) (DG 5 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 4 0))) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 83 0 0 0 0 [0,6,6])) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [3,0,3,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 4699 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 496 2 0 0 0 [7,6,1])) (DG 6 0)) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [0,3,1]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 293 2 0 0 0 [5,6,0])) (DR 5)) (DG 7 1))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 367 1 0 0 0 [6,5,2])) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [0,3,1]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2110 2 1 0 0 [5,7,6,4])) (DR 5)) (DL 5))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [0,3,1]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 496 2 0 0 0 [7,5,1])) (DG 5 0)) (DG 6 1))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 80 0 0 0 0 [0,3,1]))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 367 1 0 0 0 [6,5,2])) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 4702 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 1) (DN (SW 2896 0 1 2 0 [0,2,4,5,6,7]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 404 2 0 0 0 [6,7,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 5) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 106 2 0 0 0 [4,1,4])) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5175 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 88 1 0 0 0 [4,6,5])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5176 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5177 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 904 1 2 0 0 [0,3,1,4,5])) (DR 1)) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl53_ok : checkNarSlice certNarTbl 4706 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5183 0 2 1 0 [0,1,3,2,6,7,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 3 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 335 1 2 0 0 [2,0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 5195 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 6 1)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 6 0)) (DG 6 1)) (DR 3)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 3 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 1040 1 2 0 0 [1,0,2,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 496 2 0 0 0 [7,6,1])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (DF 5)) (SB (SW 819 0 2 0 0 [0,3,4,5,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 629 1 2 0 0 [1,0,3,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3916 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 3 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 3 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 4710 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3916 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5181 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 3 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 3 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5180 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 4714 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5182 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1360 0 1 0 0 [0,1,2,4,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 1 0 0 0 [4,7])) (DF 3) (DF 3) (DF 3)) (SB (SW 537 0 2 0 0 [0,2,3,4])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1360 0 1 0 0 [0,1,2,4,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 837 0 2 0 0 [0,2,3,4,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 4717 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 1360 0 1 0 0 [0,1,2,3,3,4]))) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 647 0 2 0 0 [0,2,3,5]))) (DL 3)) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 1 0 0 0 [3,6])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 1360 0 1 0 0 [0,1,2,3,3,4])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 3 0 0 0 0 [0,6])) (DF 5) (DF 5) (DF 5)) (SB (SW 3 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3917 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 3 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 3 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 3 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 4720 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3917 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5188 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5189 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 84 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 4723 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 5193 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 51 2 0 0 0 [4,5])) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 537 0 1 0 0 [0,3,2,5])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [3,1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5205 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 5 1))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 731 0 2 0 0 [3,4,5,6])) (DR 4))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2)) (DF 5) (SB (SW 54 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3919 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1))))) (DR 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 538 0 1 0 0 [0,3,2,4])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 4726 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5201 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 51 1 0 0 0 [3,5])) (DF 5)) (DF 2) (SB (SW 172 2 0 0 0 [5,4,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 51 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 2880 1 2 0 0 [2,4,5,7,6,0]))) (DG 4 0)) (DR 2)) (DG 3 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DR 2)) (DG 3 1)) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 163 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 1027 1 2 0 0 [0,1,2,3,4])) (DF 0) (DF 0) (DF 0)) (SB (SW 80 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2880 0 1 2 0 [0,1,2,4,5,6])) (DR 6)) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 6) (DF 5) (DF 6) (DF 5) (SB (SW 91 1 0 0 0 [2,6,5])) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 82 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2))
]
private theorem sl60_ok : checkNarSlice certNarTbl 4729 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2897 0 1 2 0 [0,2,3,4,5,7])) (DG 7 0)) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 7) (DF 5) (SB (SW 91 1 0 0 0 [2,6,5])) (DF 5) (DF 5) (DF 7)) (SB (SW 82 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3930 0 1 2 0 [0,2,3,4,5,6,7]))) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 91 1 0 0 0 [2,6,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (SB (SW 82 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 1000 1 2 0 0 [2,2,4,5,6]))))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 82 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3923 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 4 0)) (DR 2))) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DR 2))) (DR 0)))) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 49 1 0 0 0 [2,4])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (SB (SW 82 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1))
]
private theorem sl61_ok : checkNarSlice certNarTbl 4732 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DN (SW 2886 0 2 1 0 [0,2,1,4,5,3])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 6 0)) (BP 2 (DG 2 1) (DG 6 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 3 0))) (DR 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2886 0 2 1 0 [0,2,1,5,6,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0))) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 69 0 0 0 0 [5,0,2])) (DG 1 1)) (DL 6)) (DR 0)) (DL 5))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 7) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 293 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (SB (SW 824 0 1 0 0 [0,6,2,3,5])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 372 2 0 0 0 [4,5,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1026 1 2 0 0 [2,0,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 4736 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2598 2 0 1 0 [6,7,2,1,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 629 2 0 0 0 [4,3,5,1])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 431 1 2 0 0 [0,6,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 536 0 1 0 0 [0,2,6,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 5209 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 4 0)))) (DR 0)) (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2085 2 0 1 0 [6,7,1])) (DG 4 1)) (BP 2 (DN (SW 2355 0 1 2 0 [0,2,3,5,7])) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 1966 2 0 1 0 [6,7])) (DG 4 1)) (BP 2 (DN (SW 2074 2 0 1 0 [6,7,4])) (DG 4 1))) (DG 1 1))) (DR 0)))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 33 0 0 0 0 [0,2])) (DR 3)) (BP 2 (DG 6 0) (DR 3))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4))
]
private theorem sl63_ok : checkNarSlice certNarTbl 4739 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 609 1 0 0 0 [3,4,0,1])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2789 1 0 2 0 [3,4,5,0,1,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 3) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2789 1 0 2 0 [3,4,5,0,1,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3760 1 0 2 0 [3,4,0,1,2,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 84 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 4742 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3761 1 0 2 0 [3,4,0,1,2,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 13 1 0 0 0 [2,0])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5212 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 7 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 919 1 0 0 0 [2,4,3,0,1])) (DG 5 0)) (DG 6 1))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 634 1 2 0 0 [1,0,5,4])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 372 1 0 0 0 [6,3,5])) (DF 5) (DF 6) (DF 5)) (SB (SW 1164 0 2 0 0 [0,2,1,3,5,4])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl65_ok : checkNarSlice certNarTbl 4745 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 919 1 0 0 0 [2,4,3,0,1]))) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 4 0) (DN (SW 39 0 0 0 0 [0,1]))) (DL 3)) (DR 0)) (DL 2)))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 968 1 2 0 0 [1,0,4,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 927 1 2 0 0 [2,3,4,5,7]))) (DG 4 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 631 1 2 0 0 [1,0,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 834 0 2 0 0 [0,1,2,3,4])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2305 2 1 0 0 [5,7,6,4,3])) (DR 5)) (DL 5))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 11 2 0 0 0 [4,5])) (DR 4)) (DL 4))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 823 0 2 0 0 [0,2,1,3,4])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3926 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 2 1 0 0 0 [2,6])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 3 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl66_ok : checkNarSlice certNarTbl 4748 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5214 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 2 1 0 0 0 [2,6])) (DF 5) (DF 5) (DF 5)) (SB (SW 3 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3926 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 2 1 0 0 0 [2,6])) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 84 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5214 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 2 1 0 0 0 [2,6])) (DF 5) (DF 5) (DF 5)) (SB (SW 84 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl67_ok : checkNarSlice certNarTbl 4752 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 5213 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (SB (SW 2 1 0 0 0 [2,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 2 2 0 0 0 [4,3])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3929 0 2 1 0 [0,2,1,6,7,5,4]))) (BP 2 (DG 2 1) (DN (SW 3004 0 2 1 0 [0,2,1,7,3,4])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1134 1 2 0 0 [0,4,1,6,5]))) (BP 2 (DR 1) (DN (SW 768 2 1 0 0 [1,6,0,2])))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (SB (SW 1893 1 0 0 0 [7,7,5,3,6,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 4) (DF 1))
]
private theorem sl68_ok : checkNarSlice certNarTbl 4755 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5217 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 4 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 379 2 1 0 0 [1,0,2])) (DR 1)) (DG 3 0)))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (DN (SW 379 0 1 0 0 [5,6,3])))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 4 0)))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 7) (DF 4)) (SB (SW 4 1 0 0 0 [6,4])) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 7 0 0 0 0 [5,1])) (DF 3) (DF 5)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 4)))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 4 1 0 0 0 [7,5])) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 4757 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5234 1 0 2 0 [3,4,5,0,2,1,6,7])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 5 1))) (DR 3)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1))) (DR 3)))))) (DF 5) (SB (SW 88 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 5) (DF 3)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5254 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 5 1))) (DR 3))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 6 0) (DG 5 1))) (DR 3)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 979 0 2 0 0 [3,1,4,5,6])) (DR 4))) (DG 1 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DG 5 0) (DR 4))) (DG 2 0))))) (DF 2)) (DF 5) (SB (SW 54 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5250 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 51 1 0 0 0 [3,5])) (DF 5)) (DF 2) (SB (SW 88 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 4760 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 997 0 1 0 0 [0,1,2,3,4])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 87 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 220 0 1 0 0 [1,2])) (DG 5 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 87 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2235 1 2 0 0 [6,5,2,3])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (DG 6 0)) (BS 2 (DG 6 0) (DG 6 0))) (DL 4)) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 1197 0 1 0 0 [0,7,1,2,4,6])) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 844 0 2 0 0 [0,4,1,3,5])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 69 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 432 1 2 0 0 [0,4,1])) (DF 0) (DF 1) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 4763 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 496 0 1 0 0 [1,2,4]))) (BP 2 (DG 3 1) (DN (SW 496 0 1 0 0 [1,2,4])))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 7 0)) (BP 2 (DG 3 1) (DG 7 0))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 4 0))) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 4) (DF 2)) (SB (SW 1222 0 1 0 0 [0,5,1,2,6,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 6) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 218 0 1 0 0 [1,5]))) (DG 6 0)) (BS 2 (DG 6 0) (DG 6 0))) (DL 4)) (DG 1 0)))) (SB (SW 1197 0 1 0 0 [0,7,1,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 379 2 0 0 0 [5,4,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 3 1)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 2)) (DG 3 1)) (DG 1 0)))) (DF 0) (SB (SW 156 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DR 0)) (BP 1 (DG 1 0) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))
]
private theorem sl72_ok : checkNarSlice certNarTbl 4766 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [6,7,2,1,5,4]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 91 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 71 0 0 0 0 [6,0,2]))) (DL 7))) (DL 6))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2204 0 1 2 0 [1,2,4,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2235 1 2 0 0 [5,4,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3348 0 1 2 0 [1,2,4,5,6,7])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DR 3)))))) (DF 5) (DF 5) (DF 5) (DF 2) (SB (SW 1917 1 0 0 0 [3,7,5,4,0,6,1,2])) (DF 2) (DF 5) (DF 5)) (DF 3) (DF 5) (DF 3) (DF 1) (SB (SW 1917 2 0 0 0 [4,4,6,5,0,3,2,1])) (DF 1) (DF 3) (DF 3)) (DF 0) (SB (SW 684 1 2 0 0 [2,3,4,5])) (DF 0) (DF 0) (SB (SW 107 1 0 0 0 [0,2,0])) (DF 0) (SB (SW 1355 1 2 0 0 [0,3,4,1,6,5])) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 4769 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3384 2 0 1 0 [6,7,2,1,5,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)))))) (SB (SW 91 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 71 0 0 0 0 [6,0,2])) (DG 1 1)) (DL 7))) (DL 6))))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 2147 1 2 0 0 [3,5,4,6])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 323 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 2227 1 2 0 0 [5,4,6,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 2 1)) (BP 2 (DN (SW 322 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (SB (SW 26 1 0 0 0 [0,2])) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 4771 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 323 1 0 0 0 [2,3,0])) (DR 6)) (BP 2 (DN (SW 323 1 0 0 0 [2,3,0])) (DR 6))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 322 1 0 0 0 [2,3,0])) (DR 6)) (BP 2 (DN (SW 322 1 0 0 0 [2,3,0])) (DR 6))) (DG 1 1)))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 7) (DF 5)) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (SB (SW 26 1 0 0 0 [0,1])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 323 1 0 0 0 [2,3,0])) (DG 6 0))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 6 0)) (BP 2 (DN (SW 322 1 0 0 0 [2,3,0])) (DG 6 0))) (DG 1 1)))))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (SB (SW 26 1 0 0 0 [0,1])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl75_ok : checkNarSlice certNarTbl 4773 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5257 0 2 1 0 [0,2,1,5,6,7,3,4]))) (BP 2 (DG 2 1) (DN (SW 4658 2 0 1 0 [5,6,7,0,2,1,4,3])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (SB (SW 1054 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 344 0 1 0 0 [5,1,6])) (DG 1 1)) (DL 6)) (BS 1 (DG 1 0) (DL 6))) (DL 5)))) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 7) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 6) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1972 1 2 0 0 [3,5,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4065 1 0 2 0 [3,4,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 642 1 2 0 0 [0,4,6,5])) (DG 4 1))) (BS 2 (DL 1) (DG 4 0))) (BP 1 (BS 2 (DL 1) (BP 2 (DG 4 1) (DG 4 1))) (DG 3 0))))) (DF 0)) (DF 2) (SB (SW 845 0 1 0 0 [0,6,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 774 2 0 0 0 [4,6,5,2])) (DF 1) (DF 5) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 4775 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2133 1 2 0 0 [3,5,4,1])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3848 1 0 2 0 [3,4,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 642 1 2 0 0 [0,4,6,5])) (DG 4 1))) (BS 2 (DL 1) (DG 4 0))) (DL 2)))) (DF 0)) (DF 2) (SB (SW 845 0 1 0 0 [0,6,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 774 2 0 0 0 [4,6,5,2])) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5008 2 0 1 0 [5,6,7,0,2,1,4,3])) (DN (SW 3443 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (SB (SW 1561 0 1 0 0 [5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 4777 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2615 0 2 1 0 [2,1,6,7,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 1964 1 2 0 0 [5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1964 0 2 1 0 [2,1])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3365 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [6,1,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 746 0 2 0 0 [3,1,2,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [3,2])) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 5) (DF 1)) (DF 0) (SB (SW 746 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 214 1 2 0 0 [0,4])) (DR 1)) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))) (DF 0) (DF 2) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 4779 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2086 2 0 1 0 [6,7,1])) (DG 2 1)) (BP 2 (DN (SW 2080 0 2 1 0 [2,1,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2676 1 2 0 0 [3,5,4,7,0,1])) (DG 2 1)) (BP 2 (DN (SW 2023 0 1 2 0 [1,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2676 0 2 1 0 [0,2,1,6,3,4])) (DG 2 1)) (BP 2 (DN (SW 2023 1 0 2 0 [4,1,2])) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 3368 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DN (SW 2591 0 1 2 0 [1,2,5,6,7])) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 375 0 1 0 0 [6,1,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 293 0 1 0 0 [6,1,7])) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1121 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [3,2,5])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 5) (DF 1)) (DF 0) (SB (SW 1121 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 325 1 2 0 0 [0,4,6])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))) (DF 0) (DF 2) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 4780 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2795 2 1 0 0 [6,7,3,4,2,1]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 262 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 264 1 0 0 0 [3,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3383 0 1 2 0 [1,2,4,5,6,7])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2758 1 0 2 0 [3,4,5,1,2,6])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [2,0])) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 657 0 2 0 0 [0,2,6,7]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 541 0 2 0 0 [0,3,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 4781 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2906 0 1 2 0 [0,1,3,4,5,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2391 0 1 2 0 [0,1,4,5,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 1782 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 2 0 0 [3,2,6])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2125 1 2 0 0 [3,5,4,6])) (DG 2 1)) (BP 2 (DN (SW 2124 1 2 0 0 [3,5,4,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3587 0 1 2 0 [0,1,2,4,5,6,7])) (DG 5 1)) (BP 2 (DN (SW 3846 1 0 2 0 [3,4,5,1,2,7,6])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1562 0 1 0 0 [6,2,1,7,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 1758 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 510 1 2 0 0 [3,4,5])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 4784 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4787 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2265 0 1 2 0 [0,1,2,3,6]))) (DG 6 0))) (DL 4))))) (SB (SW 1225 0 1 0 0 [0,7,3,2,4,6])) (DF 6) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 1231 0 1 0 0 [0,7,1,3,2,6]))) (DG 2 0)) (DG 3 0)))))) (SB (SW 1224 0 2 0 0 [0,4,1,2,3,5])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DR 5) (DN (SW 1230 0 2 0 0 [0,4,1,2,3,5]))) (DG 3 0)) (DG 2 0)))) (DF 5) (DF 5) (DF 5) (DF 3) (DF 5) (DF 3) (DF 5) (DF 5)))) (DF 1) (SB (SW 1234 1 2 0 0 [0,2,3,4,1,5])) (DF 0) (DF 0) (DF 1) (DF 1) (SB (SW 1348 1 2 0 0 [0,2,3,4,1,5])) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 4786 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1992 0 1 2 0 [2,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1989 0 1 2 0 [2,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2081 1 0 2 0 [5,6,7])) (DG 3 1)) (BP 2 (DN (SW 2227 1 2 0 0 [6,5,7,2])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2216 0 1 2 0 [2,3,5,6])) (DG 3 1)) (BP 2 (DN (SW 3554 0 1 2 0 [0,1,2,3,4,5,6])) (DG 3 1))) (DG 2 1)))))) (DF 3) (SB (SW 1231 0 1 0 0 [0,7,1,3,2,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 2 1)) (DG 2 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 1230 0 2 0 0 [0,4,1,2,3,5])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (DG 3 0)) (DG 1 0)) (BP 0 (BS 2 (DL 5) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 918 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 1) (DF 1) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DG 2 1)) (BP 1 (DR 4) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DG 6 1)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2604 0 1 2 0 [2,3,5,6,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (SB (SW 643 2 1 0 0 [1,2,0,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 3) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 4787 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DG 2 1)) (BP 1 (DR 4) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 5) (DG 7 0)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DR 5) (DN (SW 3578 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 965 2 1 0 0 [1,3,4,5,0])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4765 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4767 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (DG 3 0) (BS 1 (BP 1 (DN (SW 1197 0 1 0 0 [0,7,1,2,4,6])) (DG 6 0)) (DG 2 0)))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 4789 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2204 0 1 2 0 [1,2,4,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2235 1 2 0 0 [5,4,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DL 3))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3348 0 1 2 0 [1,2,4,5,6,7])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [4,5,1,2,7,6])) (DG 5 1)) (DG 5 0)) (DR 3)) (DL 3))))) (DF 5) (DF 5) (DF 5) (DF 2) (SB (SW 1917 1 0 0 0 [3,7,5,4,0,6,1,2])) (DF 2) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 1) (SB (SW 1917 2 0 0 0 [4,4,6,5,0,3,2,1])) (DF 1) (DF 3) (DF 3)) (SB (SW 26 1 0 0 0 [2,0])) (SB (SW 127 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [2,0])) (SB (SW 71 1 0 0 0 [0,2,3])) (SB (SW 1355 1 2 0 0 [0,3,4,1,6,5])) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 4792 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5112 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1)) (BP 2 (DN (SW 5109 1 2 0 0 [3,5,4,7,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5110 1 2 0 0 [3,5,4,7,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DL 3))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3859 1 0 2 0 [3,4,5,1,2,7,6])) (DG 2 1)) (BP 2 (DN (SW 5105 1 0 2 0 [3,4,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5108 1 2 0 0 [3,5,4,7,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DL 3))))) (DF 2) (SB (SW 1759 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1771 1 0 0 0 [7,7,5,4,6,1,2])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 6) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1337 1 2 0 0 [0,0,3,4,1,6])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [0,4,3])) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 1) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1553 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 4793 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (BP 1 (DR 3) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2228 0 1 2 0 [1,2,4,5])))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 2610 1 2 0 0 [5,4,6,1,2]))))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (SB (SW 307 1 2 0 0 [0,1,6])) (DF 0) (DF 0) (SB (SW 216 1 2 0 0 [0,4])) (DF 1) (SB (SW 433 1 2 0 0 [0,3,4])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5260 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5412 1 2 0 0 [3,5,4,7,6,0,1,2])) (DN (SW 4076 1 0 2 0 [3,4,5,1,2,7,6])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 2601 0 1 2 0 [1,2,4,5,7])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1766 1 2 0 0 [0,0,3,4,1,6,5])) (DN (SW 792 1 2 0 0 [3,4,6,5])))) (DR 0)) (BP 1 (DG 3 0) (DR 0))))) (DF 0)) (DF 2) (SB (SW 916 1 0 0 0 [7,3,5,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1459 0 1 0 0 [6,2,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 757 2 0 0 0 [4,3,2,1])) (DF 1) (DF 1) (SB (SW 1429 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 4794 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5259 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5415 1 2 0 0 [3,5,4,7,6,0,1,2])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1754 1 2 0 0 [0,0,3,4,1,6,5])) (DR 1))) (DR 0)) (BP 1 (DG 3 0) (DR 0))))) (DF 0)) (DF 2) (SB (SW 1459 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 473 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5110 1 2 0 0 [3,5,4,7,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5108 1 2 0 0 [3,5,4,7,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))))) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1754 1 2 0 0 [0,0,3,4,1,6,5])) (DR 1))) (DR 0)) (DL 2)))) (DF 0)) (DF 2) (SB (SW 1459 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 473 0 2 0 0 [1,2,6])) (DF 1) (DF 1) (DF 1))
]
private theorem sl88_ok : checkNarSlice certNarTbl 4796 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 140 1 0 0 0 [7,3,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 0) (DF 0) (SB (SW 140 1 0 0 0 [0,2,0])) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3562 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3561 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 873 1 2 0 0 [2,0,3,4,1])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 756 1 2 0 0 [3,5,6,7])) (DR 7))) (DR 3)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DR 3)))))) (DF 2) (SB (SW 49 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (SB (SW 49 1 0 0 0 [2,3])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 1) (SB (SW 91 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 4766 0 2 1 0 [0,1,3,2,7,4,5,6])) (DG 7 0)) (DG 3 0)) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 1684 0 2 0 0 [0,4,1,2,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl89_ok : checkNarSlice certNarTbl 4798 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 224 2 0 0 0 [5,6,1]))) (DG 3 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 43 0 0 0 0 [5,1])) (DG 2 1)) (DL 6)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4766 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1222 0 1 0 0 [0,5,1,2,6,4])) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 241 0 2 0 0 [0,3,7]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1244 0 2 0 0 [0,4,1,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 241 0 1 0 0 [0,2,4]))) (DL 5))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 1244 0 1 0 0 [0,5,1,2,6,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 241 0 1 0 0 [0,2,4])) (DG 5 0)) (DG 6 1))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 4802 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 241 0 1 0 0 [0,2,4]))) (DL 5))) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 708 0 1 0 0 [5,2,6,3])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 505 0 1 0 0 [1,2,4]))) (DL 5)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (SB (SW 876 0 1 0 0 [0,5,2,6,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,7])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 2 0 0 [5,6,7])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 1178 0 2 0 0 [4,0,2,1,3,6])) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl91_ok : checkNarSlice certNarTbl 4807 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,7])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 450 0 2 0 0 [1,3,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 457 1 2 0 0 [5,6,7])) (DG 3 1)) (DG 6 1)) (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 1178 0 2 0 0 [4,0,2,1,3,6])) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 455 0 2 0 0 [1,3,7])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 5 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DL 5))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl92_ok : checkNarSlice certNarTbl 4810 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 851 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 850 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 6 1) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 2 0 0 [3,4,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 2 0 0 [3,4,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DL 5))) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (SB (SW 814 2 0 0 0 [3,4,6,5,2])) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3542 0 2 1 0 [0,1,3,2,7,6,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,7]))) (BP 2 (DG 3 1) (DG 7 0))) (DG 2 1)) (DL 4))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 4) (DF 4) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl93_ok : checkNarSlice certNarTbl 4813 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2661 0 2 1 0 [0,1,3,2,7,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,7]))) (BP 2 (DG 3 1) (DG 7 0))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3542 0 2 1 0 [0,1,3,2,7,6,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 327 0 2 0 0 [0,3,7]))) (BP 2 (DG 3 1) (DG 7 0))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 5) (DF 5) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DL 5)) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4758 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,2,4])) (DG 3 1)) (DL 5))) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 5) (DF 3) (DF 3) (SB (SW 866 0 1 0 0 [0,5,2,6,4])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl94_ok : checkNarSlice certNarTbl 4817 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4759 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 327 0 1 0 0 [0,2,5])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (SB (SW 131 1 0 0 0 [7,4,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DG 7 0)) (BP 2 (DG 6 0) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))))))) (DL 0))) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 0) (DG 5 0)) (BP 2 (DG 4 0) (DN (SW 71 1 0 0 0 [0,1,2]))))))))) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DG 4 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 851 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 1) (DG 4 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl95_ok : checkNarSlice certNarTbl 4821 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 850 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 1) (DG 4 0))) (DL 3))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 450 0 1 0 0 [1,2,3])) (DN (SW 450 0 1 0 0 [1,2,3])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 460 2 1 0 0 [7,6,3])) (DN (SW 329 0 1 0 0 [0,2,3])))) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 545 0 2 0 0 [0,1,3,7]))) (DG 6 1)) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 0 2 0 0 [0,1,3,7]))) (BP 2 (DG 7 0) (DG 7 0)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 4 0 0 0 0 [0,3])) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 1047 0 2 0 0 [4,1,3,5,6])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 44 2 0 0 0 [1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [2,0])))
]
private theorem sl96_ok : checkNarSlice certNarTbl 4825 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3545 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1)) (DL 6)) (BS 2 (BP 2 (DN (SW 3549 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1)) (DL 6))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 907 2 0 0 0 [5,6,4,3,1])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 545 0 2 0 0 [0,1,3,7])) (DG 3 1)) (DG 6 1)) (BS 2 (BP 2 (DN (SW 545 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 1048 0 2 0 0 [4,1,3,5,6])) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 545 0 1 0 0 [0,1,2,4]))) (DL 6))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 1047 0 1 0 0 [6,1,2,5,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 19 2 0 0 0 [4,1]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 851 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 4) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl97_ok : checkNarSlice certNarTbl 4828 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 850 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 4) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 460 1 2 0 0 [3,4,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DL 5)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 460 1 2 0 0 [3,4,7])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DL 5))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DG 7 0) (DN (SW 545 0 1 0 0 [0,1,2,3]))))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 5) (DF 7) (DF 4) (DF 4) (DF 5) (DF 5) (DF 7) (DF 4)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3549 0 1 2 0 [0,1,2,3,4,5,7])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl98_ok : checkNarSlice certNarTbl 4832 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 545 0 1 0 0 [0,1,2,5]))) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (SB (SW 1048 1 0 0 0 [6,5,4,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 545 0 1 0 0 [0,1,2,4]))) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 1048 0 1 0 0 [6,1,2,5,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3546 0 2 1 0 [0,1,3,2,6,7,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 92 0 0 0 0 [0,6,1])) (DG 2 1)) (DL 4)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3548 0 2 1 0 [0,1,3,2,6,7,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 189 0 0 0 0 [0,6,6,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DN (SW 4763 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 6) (DF 7) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl99_ok : checkNarSlice certNarTbl 4836 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4763 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DL 5)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DL 5)) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 104 2 0 0 0 [4,3,6])) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2625 1 2 0 0 [4,6,7,0,2,1])) (DG 3 1)) (DG 6 0))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 92 0 0 0 0 [0,7,1]))) (DL 4)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 948 2 0 0 0 [5,6,4,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4761 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4727 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 54 1 0 0 0 [3,5])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 54 1 0 0 0 [3,5]))))) (DL 0)))) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl100_ok : checkNarSlice certNarTbl 4841 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 457 0 2 0 0 [1,6,7])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 227 2 0 0 0 [5,7,6])) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 851 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (DG 4 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 850 0 2 0 0 [0,1,5,6,7])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 6 1) (DG 4 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3572 1 0 2 0 [3,4,5,0,2,1,7])) (DG 5 1))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DG 7 0) (DN (SW 3547 0 1 2 0 [0,1,2,3,4,6,7])))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 206 2 0 0 0 [4,3,5,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 7) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4))
]
private theorem sl101_ok : checkNarSlice certNarTbl 4845 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 3547 0 1 2 0 [0,1,2,3,4,6,7])) (DG 4 1))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 151 2 0 0 0 [3,4,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 3544 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 336 2 0 0 0 [5,7,6]))) (DG 4 0)) (DG 2 1)))) (DL 0))) (DF 2) (SB (SW 131 2 0 0 0 [3,4,6])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 2 0 0 0 [5,7,6,1]))) (DL 5)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (SB (SW 59 1 0 0 0 [4,3])) (DF 5) (DF 6) (DF 4) (DF 7) (DF 4) (DF 5) (DF 6)) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 3551 0 1 2 0 [0,1,2,3,4,5,7])) (DG 4 1))))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DN (SW 4764 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 171 2 0 0 0 [4,5,6])) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl102_ok : checkNarSlice certNarTbl 4850 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4764 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 160 2 0 0 0 [4,5,6])) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 545 2 0 0 0 [5,7,6,1]))) (DL 5)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 85 2 0 0 0 [3,4,6])) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 545 2 0 0 0 [5,7,6,1]))) (DL 5)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 2 0 0 0 [5,7,6,1]))) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (SB (SW 108 2 0 0 0 [3,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DG 7 0) (DN (SW 5047 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 206 2 0 0 0 [4,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4))
]
private theorem sl103_ok : checkNarSlice certNarTbl 4855 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 5047 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 151 2 0 0 0 [3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 545 2 0 0 0 [5,7,6,1]))) (DG 4 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 1678 0 2 0 0 [0,3,1,5,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 189 0 0 0 0 [0,5,5,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4103 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 3 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 6) (DN (SW 667 1 0 0 0 [2,4,3,1]))) (DL 6))) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (SB (SW 7 1 0 0 0 [2,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (DF 0) (SB (SW 10 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 120 1 0 0 0 [0,2,1]))) (SB (SW 189 0 0 0 0 [0,2,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))
]
private theorem sl104_ok : checkNarSlice certNarTbl 4860 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 545 2 0 0 0 [5,7,6,1]))) (DG 4 0)) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 1678 0 2 0 0 [0,2,1,4,3,5,6])) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 189 0 0 0 0 [0,5,5,1])) (DF 4) (DF 4) (DF 5) (DF 7) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2517 1 2 0 0 [3,5,6,2,1])) (DN (SW 469 1 2 0 0 [4,5,7]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))) (DL 0))) (SB (SW 99 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [1,3,7])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 461 0 2 0 0 [1,3,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 439 2 1 0 0 [5,6,4])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 408 2 1 0 0 [5,6,4])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl105_ok : checkNarSlice certNarTbl 4864 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2020 2 0 1 0 [6,7,2])) (DG 7 0)) (BP 2 (DN (SW 466 0 1 0 0 [1,2,3])) (DG 7 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 469 0 1 0 0 [1,2,4])) (DG 7 0)))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 567 0 1 0 0 [0,5,2,6])) (DF 5) (DF 7) (DF 5)) (SB (SW 99 0 0 0 0 [0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 0 0 0 [2,3,1])) (DG 5 1)) (BP 2 (DN (SW 287 1 0 0 0 [2,3,1])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 287 2 0 0 0 [6,7,1])) (DG 5 1)) (BP 2 (DN (SW 307 2 1 0 0 [6,2,5])) (DG 5 1))) (DG 4 0))) (BS 1 (DG 3 1) (DG 3 1))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 99 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 287 1 0 0 0 [2,3,1])) (DG 6 0)) (DL 5)) (BS 2 (BP 2 (DN (SW 843 2 1 0 0 [5,5,7,6,4])) (DG 6 0)) (DL 5))) (BP 1 (BS 2 (BP 2 (DN (SW 743 1 0 0 0 [2,4,3,1])) (DG 6 0)) (DL 5)) (DG 4 0))) (BS 1 (DG 3 1) (DG 3 1))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2))
]
private theorem sl106_ok : checkNarSlice certNarTbl 4867 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 462 2 1 0 0 [7,6,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 462 2 0 0 0 [7,5,2]))) (BP 2 (DG 2 1) (DG 7 0))) (DG 1 1)) (DL 3))) (DL 0))) (DF 3) (DF 3) (SB (SW 905 0 2 0 0 [0,1,2,3,6])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 1 0 0 [5,7,6]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 336 2 1 0 0 [5,7,6]))) (DL 5)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (SB (SW 91 2 0 0 0 [3,4,6])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 3559 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 701 1 0 0 0 [3,5,4,1]))) (DG 6 0))) (DL 3))) (DL 0))) (DF 7) (DF 6) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 7)) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 0 1 0 0 0 [0,2]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))) (DG 2 0)) (DR 3)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 201 1 0 0 0 [3,3,6,5]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1780 2 1 0 0 [1,5,6,0,2,4,3]))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [4,3,5])) (DF 3))
]
private theorem sl107_ok : checkNarSlice certNarTbl 4870 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (DG 1 0)) (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6)) (DF 0) (DF 0) (SB (SW 69 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1778 1 2 0 0 [0,2,3,4,1,5,6]))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 782 2 1 0 0 [7,6,5,4])) (DN (SW 463 1 2 0 0 [4,5,6]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 327 0 1 0 0 [0,1,4])) (DN (SW 327 0 1 0 0 [0,1,4]))))) (DL 3))) (DL 0))) (DF 0) (DF 0) (SB (SW 131 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,6]))) (DF 5) (DF 7) (DF 2) (DF 2) (DF 5) (DF 5) (DF 7) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 3555 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 336 1 0 0 0 [3,5,4])) (DG 2 1)))) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 153 1 0 0 0 [3,5,6]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 153 1 0 0 0 [3,5,6]))) (DL 3))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3))
]
private theorem sl108_ok : checkNarSlice certNarTbl 4874 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DL 6) (BP 2 (DN (SW 703 1 2 0 0 [3,5,6,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 336 1 0 0 0 [3,5,4])) (DG 2 1)))) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 91 1 0 0 0 [6,3,5])) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3557 0 1 2 0 [0,1,2,3,4,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 336 1 2 0 0 [2,3,4])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 336 1 2 0 0 [2,3,4])) (DG 4 1)) (DG 4 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 4) (DF 4) (SB (SW 91 1 0 0 0 [6,2,3])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (DG 1 0)) (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 1091 1 2 0 0 [2,3,4,5,7]))) (DG 4 0))))) (DL 0))) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,5]))) (DG 3 0))))))) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (DR 5) (BS 1 (DL 2) (BP 1 (DG 1 1) (DN (SW 49 1 0 0 0 [2,4]))))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2))
]
private theorem sl109_ok : checkNarSlice certNarTbl 4877 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (DG 1 0)) (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 1091 1 2 0 0 [2,3,4,5,7])) (DR 5)) (DG 4 0))))) (DL 0))) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,5])) (DR 4)) (DG 3 0))))))) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (DR 5) (BS 1 (DL 2) (BP 1 (DG 1 1) (DN (SW 49 1 0 0 0 [2,4]))))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 229 1 2 0 0 [3,5,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 227 1 0 0 0 [3,5,4])) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 78 1 0 0 0 [3,5,6])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 78 1 0 0 0 [3,5,6])) (DG 1 1)) (DL 3))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 525 1 2 0 0 [3,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 227 1 0 0 0 [3,5,4])) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 104 1 0 0 0 [3,6,5])) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl110_ok : checkNarSlice certNarTbl 4881 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 2 1 0 0 [7,6,3])) (DN (SW 485 1 2 0 0 [3,4,6]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 2 1 0 0 [7,6,3])) (DN (SW 329 0 1 0 0 [0,1,3]))) (DG 4 0)) (DG 1 1)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 1181 0 1 0 0 [5,0,1,6,2,3])) (DF 4) (DF 4) (DF 7) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 1 2 0 0 [3,4,5,7]))) (DL 6))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 6) (DF 2) (DF 2) (DF 7) (DF 6) (DF 6) (DF 2)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 16 1 0 0 0 [2,0]))) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 4) (DF 3) (DF 3) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 2 0) (BP 2 (DG 7 0) (DN (SW 4763 1 0 2 0 [3,5,4,0,1,2,6,7]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2)) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 5) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 849 1 2 0 0 [3,4,5,6,7])) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 4 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 4) (DF 3) (DF 3) (DF 1))
]
private theorem sl111_ok : checkNarSlice certNarTbl 4884 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 396 1 2 0 0 [3,4,5])) (DN (SW 469 1 2 0 0 [4,5,7]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 80 0 0 0 0 [6,0,2])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 588 2 1 0 0 [5,7,6,4])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 6 1) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 466 1 2 0 0 [2,3,6])) (DN (SW 469 1 2 0 0 [2,3,7]))) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)) (SB (SW 49 1 0 0 0 [5,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 588 2 1 0 0 [4,7,6,2])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3))
]
private theorem sl112_ok : checkNarSlice certNarTbl 4888 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 2 1 0 0 [4,7,6,2]))) (DL 4))) (BP 1 (DG 2 0) (DG 2 0))) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,1]))) (SB (SW 4 0 0 0 0 [0,1])) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)) (SB (SW 72 1 0 0 0 [5,3,2])) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4) (DF 4) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2]))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1559 1 2 0 0 [0,3,4,1,6,5]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2020 1 0 2 0 [4,5,2]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3363 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 1302 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (SB (SW 1034 0 1 0 0 [6,7,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 880 0 2 0 0 [0,3,2,4,5])) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl113_ok : checkNarSlice certNarTbl 4892 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 251 2 1 0 0 [5,7,3]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 566 0 1 0 0 [0,5,6,3])) (DF 2) (DF 2) (SB (SW 49 1 0 0 0 [6,3])) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 383 1 2 0 0 [3,4,5]))) (BP 2 (DG 2 1) (DN (SW 736 1 2 0 0 [3,4,5,7])))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 1245 0 1 0 0 [0,6,1,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 1537 1 2 0 0 [2,3,4,5,6,7])) (DG 7 0)) (DG 4 0)) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 1537 1 2 0 0 [2,3,4,5,6,7])) (DG 7 0)) (DG 4 0)) (DG 3 0)))) (DL 0))) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1537 1 2 0 0 [0,2,3,4,5,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 2) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [2,4,5])) (DG 4 0)) (DL 2)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))) (DF 1)) (DF 4) (DF 4) (SB (SW 172 1 0 0 0 [2,5,3])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7))
]
private theorem sl114_ok : checkNarSlice certNarTbl 4895 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 1525 1 2 0 0 [2,3,4,5,6,7]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 1526 2 1 0 0 [5,7,6,2,4,3]))) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 1525 1 2 0 0 [2,3,4,5,6,7]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 1526 2 1 0 0 [5,7,6,2,4,3]))) (DG 4 0))))) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 1 2 0 0 [0,2,3,4,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1526 2 1 0 0 [4,6,5,0,3,2]))) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 1 2 0 0 [1,2,3,4,5,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1526 2 1 0 0 [4,6,5,1,3,2]))) (DG 3 0))))))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 1525 1 2 0 0 [2,3,4,5,6,7]))) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 1525 1 2 0 0 [2,3,4,5,6,7]))) (DG 4 0))))) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 1 2 0 0 [0,2,3,4,5,6]))) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1525 1 2 0 0 [1,2,3,4,5,6]))) (DG 3 0))))))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1))
]
private theorem sl115_ok : checkNarSlice certNarTbl 4898 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2211 2 1 0 0 [7,6,5,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 422 0 1 0 0 [6,3,5])) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 621 1 0 0 0 [2,4,3,1]))) (DL 5)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (SB (SW 878 0 1 0 0 [0,5,1,2,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3565 0 2 1 0 [0,2,1,6,7,3,4])) (DG 4 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4780 0 2 1 0 [0,2,1,5,6,7,3,4])) (DG 4 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (SB (SW 1131 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (SB (SW 1560 1 0 0 0 [6,4,3,5,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 1560 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl116_ok : checkNarSlice certNarTbl 4900 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4756 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1439 0 1 0 0 [6,2,1,7,3,5])) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1893 1 0 0 0 [7,7,5,3,6,6,1,2])) (DG 4 0)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 251 2 1 0 0 [5,7,3]))) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 921 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (SB (SW 873 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3562 0 1 2 0 [0,1,2,3,4,5,6])) (DN (SW 2666 0 1 2 0 [0,1,2,4,5,6]))) (BP 2 (DN (SW 3561 0 1 2 0 [0,1,2,3,4,5,6])) (DG 7 0))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1561 0 1 0 0 [5,2,1,6,3,4])) (DG 4 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl117_ok : checkNarSlice certNarTbl 4903 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 3561 0 1 2 0 [0,1,2,3,4,5,6])) (DG 7 0))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 3561 0 1 2 0 [0,1,2,3,4,5,6])) (DN (SW 2665 0 1 2 0 [0,1,2,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 383 1 2 0 0 [3,4,5]))) (BP 2 (DG 2 1) (DN (SW 736 1 2 0 0 [3,4,5,7])))) (BS 2 (DG 5 0) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 1246 0 1 0 0 [0,6,1,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3562 0 1 2 0 [0,1,2,3,4,5,6]))) (BP 2 (DG 2 1) (DN (SW 3561 0 1 2 0 [0,1,2,3,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 873 0 1 0 0 [0,5,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl118_ok : checkNarSlice certNarTbl 4906 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DN (SW 3561 0 1 2 0 [0,1,2,3,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 7 0)) (BP 2 (DG 2 1) (DN (SW 3561 0 1 2 0 [0,1,2,3,4,5,6])))) (BS 2 (DG 4 0) (DG 4 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3526 0 1 2 0 [0,1,2,3,4,5,7]))) (DG 2 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 625 1 2 0 0 [1,3,4,7])) (DG 4 1)) (DG 5 1)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 2) (DF 1) (DF 6) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3842 2 0 1 0 [5,7,6,1,2,4,3])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3) (DF 4)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl119_ok : checkNarSlice certNarTbl 4910 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2849 2 0 1 0 [5,7,6,1,2,4])) (DG 4 1)) (DL 5)) (DG 2 1)) (DL 3))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DL 3))) (DL 0)))) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 143 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 2 0 1 0 [5,6,3])) (DG 5 0)) (BP 2 (DG 7 0) (DG 5 0))) (DG 3 0)) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 4 0) (DG 3 0)) (BP 2 (DG 5 0) (DG 3 0)))) (DL 0)))) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 143 1 0 0 0 [2,6,4])) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 3549 0 1 2 0 [0,1,2,3,4,5,7]))) (DL 6))) (DL 4))) (DL 0))) (SB (SW 7 0 0 0 0 [0,3])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 6 0 0 0 0 [0,6]))) (SB (SW 7 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 6 0 0 0 0 [0,4]))) (SB (SW 7 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [2,0])))
]
private theorem sl120_ok : checkNarSlice certNarTbl 4915 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 667 0 2 0 0 [0,1,3,7]))) (BP 2 (DG 7 0) (DG 7 0)))) (DL 4))) (DL 0))) (SB (SW 7 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 6 0 0 0 0 [0,4]))) (SB (SW 7 0 0 0 0 [0,3])) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (SB (SW 6 0 0 0 0 [0,6]))) (SB (SW 7 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4643 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 1))) (DR 4)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1032 1 0 0 0 [4,6,7,7,2])) (DR 4)))) (DL 0)))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 1790 0 2 0 0 [4,4,1,2,3,5,6])) (DR 5)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4643 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DR 4)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1790 0 2 0 0 [4,4,1,2,3,5,6]))))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl121_ok : checkNarSlice certNarTbl 4918 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4643 0 2 1 0 [0,1,3,2,5,6,7,4])))) (BS 2 (DG 3 0) (DG 7 1))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1032 2 0 0 0 [5,7,4,4,3]))))) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4643 0 1 2 0 [0,1,2,3,4,5,6,7]))))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [4,5,7])) (DG 5 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DL 3))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 5)) (SB (SW 1223 2 1 0 0 [1,5,0,2,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1223 2 1 0 0 [1,5,0,2,4,3]))) (DF 4) (DF 3) (DF 5) (DF 1) (DF 3) (DF 1) (DF 3) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 626 1 2 0 0 [2,3,4,7])) (DG 4 1)) (DL 5)) (DG 1 1)) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 2) (DL 3))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 819 1 2 0 0 [0,1,4,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 143 1 0 0 0 [2,6,3])) (DF 4) (DF 5) (DF 4))
]
private theorem sl122_ok : checkNarSlice certNarTbl 4921 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2625 0 2 1 0 [0,2,7,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 92 1 0 0 0 [3,7,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 897 1 2 0 0 [0,4,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 1) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 1 2 0 0 [2,3,4,7]))) (DG 5 1))) (DG 1 0))) (DL 0))) (SB (SW 1277 1 2 0 0 [0,2,3,5,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2]))) (SB (SW 72 1 0 0 0 [6,4,3])) (DF 5) (DF 7) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 44 1 0 0 0 [6,3]))) (SB (SW 39 0 0 0 0 [0,1])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 44 2 0 0 0 [2,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 545 1 2 0 0 [2,3,4,7])) (DG 4 1)) (DG 5 1))) (DG 1 0))) (DL 0))) (SB (SW 895 1 2 0 0 [0,2,3,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 7) (DF 5) (SB (SW 44 1 0 0 0 [6,3])) (DF 4) (DF 7) (DF 4) (DF 5) (SB (SW 16 1 0 0 0 [2,6]))) (SB (SW 58 2 0 0 0 [4,5])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4))
]
private theorem sl123_ok : checkNarSlice certNarTbl 4925 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2330 0 1 2 0 [0,1,4,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1048 2 1 0 0 [1,6,5,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3379 0 2 1 0 [2,1,6,7,3,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1074 0 2 0 0 [3,1,2,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 19 0 0 0 0 [0,3]))) (SB (SW 589 0 1 0 0 [0,2,6,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3479 0 2 1 0 [0,2,1,6,7,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1134 1 0 0 0 [7,3,6,1,2])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1247 1 2 0 0 [0,0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3477 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 797 0 1 0 0 [0,6,2,1,7]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 724 0 2 0 0 [3,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 724 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl124_ok : checkNarSlice certNarTbl 4928 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5066 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 0 1 0 0 [5,5,2,1,6,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4657 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 1596 0 1 0 0 [0,5,2,1,6,3,4]))))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5011 2 0 1 0 [5,6,7,0,2,1,4,3])) (DG 2 1)) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DL 6))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4670 0 1 2 3 [0,1,2,3,4,5,6,7])) (DN (SW 4669 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 91 0 0 0 0 [0,3,2])) (DN (SW 91 0 0 0 0 [0,3,2]))) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [1,0,2])) (DN (SW 91 1 0 0 0 [1,0,2]))) (DL 4)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7))
]
private theorem sl125_ok : checkNarSlice certNarTbl 4932 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4671 0 1 2 3 [0,1,2,3,4,5,6,7])) (DR 6)) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 91 0 0 0 0 [0,3,2])) (DR 4)) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [1,0,2])) (DR 4)) (DL 4)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1704 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4672 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 6 0)) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 91 0 0 0 0 [0,3,2])) (DG 4 0)) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [1,0,2])) (DG 4 0)) (DL 4)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1704 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6))
]
private theorem sl126_ok : checkNarSlice certNarTbl 4936 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4673 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 247 1 0 0 0 [3,5,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 247 0 2 0 0 [0,2,3])) (DR 3)) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 247 2 1 0 0 [4,5,0])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 2631 0 1 2 0 [0,1,2,3,4,7])) (DG 7 0)) (DG 3 0)) (DR 4))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 99 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,4])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 2 1 0 0 [6,7,5])) (DG 5 1)) (DG 5 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,3,4])) (DR 6)) (DG 5 0)) (DR 3))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 99 2 0 0 0 [3,4,5])) (DF 2) (DF 2) (SB (SW 12 2 0 0 0 [4,3])) (DF 2) (DF 3) (DF 2))
]
private theorem sl127_ok : checkNarSlice certNarTbl 4938 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 524 0 1 0 0 [0,1,2,5])) (DG 6 1)) (DG 3 0)) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 12 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 524 0 1 0 0 [0,1,2,5])) (DG 6 0)) (DG 3 0)) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (SB (SW 12 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4664 0 1 2 3 [0,1,2,3,4,5,6,7])) (DR 6)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3492 0 1 2 0 [0,1,2,3,4,6,7])) (DR 6)) (BP 2 (DN (SW 2963 0 1 2 0 [0,1,2,4,5,6])) (DR 6))) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 806 0 1 0 0 [0,6,1,2,4])) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3492 0 1 2 0 [0,1,2,3,4,5,6])) (DR 5)) (BP 2 (DN (SW 4096 0 1 2 0 [0,1,2,3,5,6,7])) (DR 5))) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 921 0 1 0 0 [0,1,2,6,4])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 4941 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 0 0 0 [5,4,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 597 0 2 0 0 [0,1,3,5])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 0 0 0 [5,4,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 327 0 2 0 0 [0,3,5])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 450 1 0 0 0 [5,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 227 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 39 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [7,6,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [7,6,1]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 670 2 0 0 0 [4,6,5,1])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 4946 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [7,5,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [7,5,1]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 329 0 2 0 0 [0,3,5])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 450 1 0 0 0 [4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 227 0 1 0 0 [0,1,2]))) (DL 6))) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (SB (SW 804 2 0 0 0 [4,5,6,3,1])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [7,6,1]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [7,5,1]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DN (SW 227 0 1 0 0 [0,1,2])))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 7) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 4950 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 460 2 0 0 0 [7,6,1])) (DN (SW 227 0 1 0 0 [0,1,2])))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 5) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4666 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 461 1 0 0 0 [5,4,1]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 461 1 0 0 0 [5,4,1])) (DG 3 1)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 670 1 0 0 0 [7,5,4,1])) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 810 0 1 0 0 [0,1,2,3,4])) (DN (SW 463 1 2 0 0 [4,5,7]))))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 131 1 0 0 0 [6,3,4])) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl131_ok : checkNarSlice certNarTbl 4955 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 811 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [7,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 39 0 0 0 0 [4,1])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 229 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 78 0 0 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [5,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 460 1 0 0 0 [4,3,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 229 0 1 0 0 [0,1,2])) (DG 5 1))))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 104 0 0 0 0 [0,6,1])) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 4960 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 3 1) (DN (SW 229 0 1 0 0 [0,1,2])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,6])))) (DR 0)) (DL 0)))) (DF 2)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 4 1)) (BP 2 (DN (SW 809 2 0 0 0 [5,7,6,0,1])) (DG 4 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 4 1)) (BP 2 (DN (SW 809 2 0 0 0 [5,7,6,0,1])) (DG 4 1))) (DR 3))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (DN (SW 806 2 0 0 0 [3,3,6,5,1])) (DR 3))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 190 0 0 0 0 [5,0,5,1])) (DF 4) (DF 4) (SB (SW 12 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 460 2 0 0 0 [7,6,1])) (DN (SW 525 0 2 0 0 [0,1,5,6])))))) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 4963 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2247 0 2 1 0 [2,1,7,3])) (DG 2 1)) (DL 5)) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 526 0 1 0 0 [5,0,1,4])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 526 2 1 0 0 [1,4,6,3])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [4,5,7])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [7,5])) (DG 5 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,6])) (DG 7 0)) (BP 2 (DN (SW 2631 1 0 2 0 [2,4,3,5,0,7])) (DG 7 0))) (DR 2))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 5) (SB (SW 71 1 0 0 0 [6,2,5])) (DF 5) (DF 5) (SB (SW 180 1 0 0 0 [6,2,6,4])) (DF 5) (DF 7) (DF 5)) (DF 1) (SB (SW 176 2 0 0 0 [3,4,5])) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,2])) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2087 0 2 1 0 [2,4,5])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 28 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 28 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1))
]
private theorem sl134_ok : checkNarSlice certNarTbl 4966 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4689 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1)) (DL 5)) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3 1 0 0 0 [1,0])) (DG 3 1)) (DL 4)) (DR 0)) (DL 1)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,5])) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4690 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 183 1 0 0 0 [2,0,0,3])) (DR 1)) (DL 5)) (DR 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4688 0 2 1 0 [0,2,1,6,7,3,5,4])) (DG 2 1)) (DL 6)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 813 0 1 0 0 [0,2,1,3,5])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 183 1 0 0 0 [2,0,0,3])) (DR 1)) (DL 5)) (DR 0)) (DL 2))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl135_ok : checkNarSlice certNarTbl 4969 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 232 0 2 0 0 [0,2,7])) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 4 0) (DR 1))) (DR 0)) (DL 2))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4692 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 4 1)) (DL 5)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 835 1 2 0 0 [0,1,3,4,5])) (DG 3 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2849 2 0 1 0 [5,7,6,1,2,4])) (DG 4 1)) (DL 5)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DL 3)) (DR 5)) (DL 0)))) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 143 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl136_ok : checkNarSlice certNarTbl 4972 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 249 1 0 0 0 [4,5,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 7 0 0 0 0 [7,1])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 7 0 0 0 0 [4,1])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2850 1 0 2 0 [2,4,3,6,5,7])) (DG 6 0)) (BP 2 (DG 7 0) (DG 6 0))) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)) (DF 6) (DF 7) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 6) (DF 2) (DF 2) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 2 0 1 0 [5,6,3])) (DG 5 0)) (BP 2 (DG 7 0) (DG 5 0))) (DG 3 0)) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 3 0)) (BP 2 (DG 5 0) (DG 3 0))) (DR 2)) (DL 0)))) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 143 1 0 0 0 [2,6,4])) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 1 2 0 0 [3,4,5,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 144 1 0 0 0 [3,5,4])) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1715 1 2 0 0 [2,0,3,4,5,1,6])) (DF 0) (DF 0) (DF 1)) (SB (SW 85 2 0 0 0 [3,4,5])) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl137_ok : checkNarSlice certNarTbl 4975 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 1 2 0 0 [3,4,5,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 92 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 1)) (SB (SW 72 1 0 0 0 [6,5,4])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (SB (SW 72 2 0 0 0 [3,4,5])) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 545 1 2 0 0 [3,4,5,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 92 1 0 0 0 [2,0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 58 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 1 2 0 0 [2,3,4,7]))) (DG 5 1))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 92 1 0 0 0 [1,0,2]))) (BP 2 (DG 4 0) (DG 4 0)))) (DL 0)))) (DF 0) (DF 0) (DF 1)) (SB (SW 72 1 0 0 0 [6,4,3])) (DF 5) (DF 5) (DF 7) (DF 7) (DF 5) (DF 5) (DF 5)) (SB (SW 72 2 0 0 0 [2,4,5])) (DF 1) (DF 1) (DF 2) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl138_ok : checkNarSlice certNarTbl 4979 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 545 1 2 0 0 [2,3,4,7])) (DG 4 1)) (DG 5 1))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 92 1 0 0 0 [1,0,2])) (DG 3 1)) (BP 2 (DG 4 0) (DG 3 1)))) (DL 0)))) (DF 0) (DF 0) (DF 1)) (DF 7) (DF 5) (DF 5) (DF 4) (DF 7) (DF 4) (DF 5) (DF 5)) (SB (SW 58 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 2) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3583 0 2 1 0 [0,2,1,6,7,4,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4775 0 2 1 0 [0,2,1,6,7,3,4,5]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (SB (SW 1074 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 380 0 2 0 0 [3,2,4]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 1322 0 1 0 0 [0,6,2,3,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1322 2 1 0 0 [1,1,5,0,0,4])) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4775 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [5,2,1,6,4]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1295 0 2 0 0 [3,3,1,2,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 1295 1 2 0 0 [0,0,2,3,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl139_ok : checkNarSlice certNarTbl 4982 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 451 1 0 0 0 [6,5,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 1 0 0 0 [4,6,5,2])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (DL 4))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 82 1 0 0 0 [0,2,4])) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 451 1 0 0 0 [5,4,1])) (DG 7 0)) (DL 6)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 1 0 0 0 [3,5,4,2])) (DG 7 0)) (DL 6)) (DG 2 1)) (DL 3))) (DL 0))) (DF 7) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (SB (SW 82 1 0 0 0 [0,1,3])) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 451 1 0 0 0 [5,4,1])) (DG 6 0)) (DG 6 1)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 1 0 0 0 [3,5,4,2])) (DG 6 0)) (BP 2 (DG 7 0) (DG 6 0))) (DG 2 1)) (DL 3))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 82 1 0 0 0 [0,1,3])) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl140_ok : checkNarSlice certNarTbl 4985 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 7 0) (DN (SW 545 0 1 0 0 [0,1,2,5]))) (BP 2 (DG 7 0) (DG 7 0)))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (SB (SW 72 0 0 0 0 [6,3,1])) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (SB (SW 44 0 0 0 0 [6,1]))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 7) (DF 7) (SB (SW 44 0 0 0 0 [6,1])) (DF 3) (DF 7) (DF 3) (DF 7) (SB (SW 16 0 0 0 0 [0,6]))) (SB (SW 58 2 0 0 0 [4,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 58 2 0 0 0 [5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 7) (DF 7) (SB (SW 44 0 0 0 0 [5,1])) (DF 3) (DF 7) (DF 3) (DF 7) (SB (SW 16 0 0 0 0 [0,5]))) (SB (SW 58 2 0 0 0 [3,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl141_ok : checkNarSlice certNarTbl 4988 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 7) (DF 6) (DF 3) (DF 7) (DF 3) (DF 7) (DF 6)) (DF 5) (DF 5) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 6)) (SB (SW 58 1 0 0 0 [2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DN (SW 545 0 1 0 0 [0,1,2,4]))) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 58 1 0 0 0 [5,4])) (DF 6) (DF 5) (DF 5) (SB (SW 895 0 1 0 0 [6,1,2,3,5])) (DF 6) (DF 6) (DF 5)) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [3,1])) (DF 2) (DF 4) (DF 2) (DF 4) (SB (SW 16 0 0 0 0 [0,3]))) (SB (SW 58 1 0 0 0 [1,2])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (SB (SW 19 1 0 0 0 [4,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 579 0 2 0 0 [4,1,3,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 6)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 849 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 85 0 0 0 0 [7,0,1])) (DF 3)) (DF 4) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (DF 5) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl142_ok : checkNarSlice certNarTbl 4991 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 2549 0 1 2 0 [1,2,3,5,7])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (SB (SW 59 1 0 0 0 [2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DN (SW 3551 0 1 2 0 [0,1,2,3,4,5,7])) (DG 4 1)))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 849 0 1 0 0 [0,1,2,4,5])))) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 849 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 3) (SB (SW 151 1 0 0 0 [7,4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (SB (SW 160 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 7 0) (DN (SW 4764 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 2 1)))) (DL 0))) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 85 0 0 0 0 [3,0,1])) (DF 2)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl143_ok : checkNarSlice certNarTbl 4995 sl143 = true := rfl

theorem nar_part9_ok : ∀ i, 4500 ≤ i → i < 5000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 4766
  · 
    by_cases h1 : i < 4649
    · 
      by_cases h2 : i < 4572
      · 
        by_cases h3 : i < 4534
        · 
          by_cases h4 : i < 4511
          · 
            by_cases h5 : i < 4505
            · 
              by_cases h6 : i < 4502
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 4502; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 4505; omega)
            · 
              by_cases h7 : i < 4507
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 4507; omega)
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 4511; omega)
          · 
            by_cases h8 : i < 4519
            · 
              by_cases h9 : i < 4515
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 4515; omega)
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 4519; omega)
            · 
              by_cases h10 : i < 4524
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 4524; omega)
              · 
                by_cases h11 : i < 4529
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 4529; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 4534; omega)
        · 
          by_cases h12 : i < 4551
          · 
            by_cases h13 : i < 4542
            · 
              by_cases h14 : i < 4538
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 4538; omega)
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 4542; omega)
            · 
              by_cases h15 : i < 4546
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 4546; omega)
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 4551; omega)
          · 
            by_cases h16 : i < 4560
            · 
              by_cases h17 : i < 4556
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 4556; omega)
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 4560; omega)
            · 
              by_cases h18 : i < 4564
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 4564; omega)
              · 
                by_cases h19 : i < 4568
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 4568; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 4572; omega)
      · 
        by_cases h20 : i < 4613
        · 
          by_cases h21 : i < 4592
          · 
            by_cases h22 : i < 4582
            · 
              by_cases h23 : i < 4577
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 4577; omega)
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 4582; omega)
            · 
              by_cases h24 : i < 4587
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 4587; omega)
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 4592; omega)
          · 
            by_cases h25 : i < 4600
            · 
              by_cases h26 : i < 4596
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 4596; omega)
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 4600; omega)
            · 
              by_cases h27 : i < 4605
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 4605; omega)
              · 
                by_cases h28 : i < 4609
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 4609; omega)
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 4613; omega)
        · 
          by_cases h29 : i < 4629
          · 
            by_cases h30 : i < 4622
            · 
              by_cases h31 : i < 4618
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 4618; omega)
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 4622; omega)
            · 
              by_cases h32 : i < 4626
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 4626; omega)
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 4629; omega)
          · 
            by_cases h33 : i < 4639
            · 
              by_cases h34 : i < 4634
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 4634; omega)
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 4639; omega)
            · 
              by_cases h35 : i < 4642
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 4642; omega)
              · 
                by_cases h36 : i < 4645
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 4645; omega)
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 4649; omega)
    · 
      by_cases h37 : i < 4710
      · 
        by_cases h38 : i < 4675
        · 
          by_cases h39 : i < 4660
          · 
            by_cases h40 : i < 4655
            · 
              by_cases h41 : i < 4652
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 4652; omega)
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 4655; omega)
            · 
              by_cases h42 : i < 4658
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 4658; omega)
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 4660; omega)
          · 
            by_cases h43 : i < 4666
            · 
              by_cases h44 : i < 4662
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 4662; omega)
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 4666; omega)
            · 
              by_cases h45 : i < 4669
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 4669; omega)
              · 
                by_cases h46 : i < 4672
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 4672; omega)
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 4675; omega)
        · 
          by_cases h47 : i < 4692
          · 
            by_cases h48 : i < 4684
            · 
              by_cases h49 : i < 4680
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 4680; omega)
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 4684; omega)
            · 
              by_cases h50 : i < 4688
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 4688; omega)
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 4692; omega)
          · 
            by_cases h51 : i < 4699
            · 
              by_cases h52 : i < 4695
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 4695; omega)
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 4699; omega)
            · 
              by_cases h53 : i < 4702
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 4702; omega)
              · 
                by_cases h54 : i < 4706
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 4706; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 4710; omega)
      · 
        by_cases h55 : i < 4739
        · 
          by_cases h56 : i < 4723
          · 
            by_cases h57 : i < 4717
            · 
              by_cases h58 : i < 4714
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 4714; omega)
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 4717; omega)
            · 
              by_cases h59 : i < 4720
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 4720; omega)
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 4723; omega)
          · 
            by_cases h60 : i < 4729
            · 
              by_cases h61 : i < 4726
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 4726; omega)
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 4729; omega)
            · 
              by_cases h62 : i < 4732
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 4732; omega)
              · 
                by_cases h63 : i < 4736
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 4736; omega)
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 4739; omega)
        · 
          by_cases h64 : i < 4752
          · 
            by_cases h65 : i < 4745
            · 
              by_cases h66 : i < 4742
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 4742; omega)
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 4745; omega)
            · 
              by_cases h67 : i < 4748
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 4748; omega)
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 4752; omega)
          · 
            by_cases h68 : i < 4757
            · 
              by_cases h69 : i < 4755
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 4755; omega)
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 4757; omega)
            · 
              by_cases h70 : i < 4760
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 4760; omega)
              · 
                by_cases h71 : i < 4763
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 4763; omega)
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 4766; omega)
  · 
    by_cases h72 : i < 4874
    · 
      by_cases h73 : i < 4802
      · 
        by_cases h74 : i < 4784
        · 
          by_cases h75 : i < 4775
          · 
            by_cases h76 : i < 4771
            · 
              by_cases h77 : i < 4769
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 4769; omega)
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 4771; omega)
            · 
              by_cases h78 : i < 4773
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 4773; omega)
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 4775; omega)
          · 
            by_cases h79 : i < 4779
            · 
              by_cases h80 : i < 4777
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 4777; omega)
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 4779; omega)
            · 
              by_cases h81 : i < 4780
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 4780; omega)
              · 
                by_cases h82 : i < 4781
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 4781; omega)
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 4784; omega)
        · 
          by_cases h83 : i < 4792
          · 
            by_cases h84 : i < 4787
            · 
              by_cases h85 : i < 4786
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 4786; omega)
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 4787; omega)
            · 
              by_cases h86 : i < 4789
              · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 4789; omega)
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 4792; omega)
          · 
            by_cases h87 : i < 4794
            · 
              by_cases h88 : i < 4793
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 4793; omega)
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 4794; omega)
            · 
              by_cases h89 : i < 4796
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 4796; omega)
              · 
                by_cases h90 : i < 4798
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 4798; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 4802; omega)
      · 
        by_cases h91 : i < 4836
        · 
          by_cases h92 : i < 4817
          · 
            by_cases h93 : i < 4810
            · 
              by_cases h94 : i < 4807
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 4807; omega)
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 4810; omega)
            · 
              by_cases h95 : i < 4813
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 4813; omega)
              · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 4817; omega)
          · 
            by_cases h96 : i < 4825
            · 
              by_cases h97 : i < 4821
              · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 4821; omega)
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 4825; omega)
            · 
              by_cases h98 : i < 4828
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 4828; omega)
              · 
                by_cases h99 : i < 4832
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 4832; omega)
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 4836; omega)
        · 
          by_cases h100 : i < 4855
          · 
            by_cases h101 : i < 4845
            · 
              by_cases h102 : i < 4841
              · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 4841; omega)
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 4845; omega)
            · 
              by_cases h103 : i < 4850
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 4850; omega)
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 4855; omega)
          · 
            by_cases h104 : i < 4864
            · 
              by_cases h105 : i < 4860
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 4860; omega)
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 4864; omega)
            · 
              by_cases h106 : i < 4867
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 4867; omega)
              · 
                by_cases h107 : i < 4870
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 4870; omega)
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 4874; omega)
    · 
      by_cases h108 : i < 4936
      · 
        by_cases h109 : i < 4903
        · 
          by_cases h110 : i < 4888
          · 
            by_cases h111 : i < 4881
            · 
              by_cases h112 : i < 4877
              · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 4877; omega)
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 4881; omega)
            · 
              by_cases h113 : i < 4884
              · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 4884; omega)
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 4888; omega)
          · 
            by_cases h114 : i < 4895
            · 
              by_cases h115 : i < 4892
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 4892; omega)
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 4895; omega)
            · 
              by_cases h116 : i < 4898
              · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 4898; omega)
              · 
                by_cases h117 : i < 4900
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 4900; omega)
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 4903; omega)
        · 
          by_cases h118 : i < 4918
          · 
            by_cases h119 : i < 4910
            · 
              by_cases h120 : i < 4906
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 4906; omega)
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 4910; omega)
            · 
              by_cases h121 : i < 4915
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 4915; omega)
              · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 4918; omega)
          · 
            by_cases h122 : i < 4925
            · 
              by_cases h123 : i < 4921
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 4921; omega)
              · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 4925; omega)
            · 
              by_cases h124 : i < 4928
              · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 4928; omega)
              · 
                by_cases h125 : i < 4932
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 4932; omega)
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 4936; omega)
      · 
        by_cases h126 : i < 4969
        · 
          by_cases h127 : i < 4950
          · 
            by_cases h128 : i < 4941
            · 
              by_cases h129 : i < 4938
              · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 4938; omega)
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 4941; omega)
            · 
              by_cases h130 : i < 4946
              · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 4946; omega)
              · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 4950; omega)
          · 
            by_cases h131 : i < 4960
            · 
              by_cases h132 : i < 4955
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 4955; omega)
              · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 4960; omega)
            · 
              by_cases h133 : i < 4963
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 4963; omega)
              · 
                by_cases h134 : i < 4966
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 4966; omega)
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 4969; omega)
        · 
          by_cases h135 : i < 4982
          · 
            by_cases h136 : i < 4975
            · 
              by_cases h137 : i < 4972
              · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 4972; omega)
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 4975; omega)
            · 
              by_cases h138 : i < 4979
              · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 4979; omega)
              · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 4982; omega)
          · 
            by_cases h139 : i < 4988
            · 
              by_cases h140 : i < 4985
              · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 4985; omega)
              · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 4988; omega)
            · 
              by_cases h141 : i < 4991
              · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 4991; omega)
              · 
                by_cases h142 : i < 4995
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 4995; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 5000; omega)

end NarP09

end XYXAvoid
