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
# Shared Narayana Library Verification Part 22 (states 11000..11499)
-/

@[expose] public section

namespace XYXAvoid

section NarP22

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10564 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10318 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10543 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4496 0 1 2 0 [0,1,2,3,5,6,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10544 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4496 0 1 2 0 [0,1,2,3,5,6,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1058 1 0 0 0 [4,8,6,7,3])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 11000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10969 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4150 2 1 0 0 [7,8,6,5,0,3,2])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 10520 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 4393 2 0 1 0 [7,8,0,1,2,4,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 3206 2 0 1 0 [7,8,0,1,2,5]))) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 3202 2 1 0 0 [7,9,8,4,0,3]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 2 1 0 0 [7,9,8,5,4,0,3,1]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,9]))) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 11003 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10520 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4393 2 0 1 0 [7,8,0,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 3206 2 0 1 0 [7,8,0,1,2,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10534 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,9,7])))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1])))) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2])))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (SB (SW 1426 1 0 0 0 [7,3,5,4,6,0])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5))
]
private theorem sl2_ok : checkNarSlice certNarTbl 11006 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10534 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 3091 1 2 0 0 [3,5,4,6,9,7])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0))) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10564 1 2 0 0 [3,5,4,6,8,9,7,0,2,1])))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (DG 7 1)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 7) (DF 6) (DF 5))
]
private theorem sl3_ok : checkNarSlice certNarTbl 11008 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10537 2 1 0 0 [6,9,8,7,5,4,3,0,2,1]))) (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1])))) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1800 1 0 0 0 [7,5,4,3,6,0,2])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10537 2 1 0 0 [6,9,8,7,5,4,3,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2])) (DG 7 0)) (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0))) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))
]
private theorem sl4_ok : checkNarSlice certNarTbl 11010 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10969 2 1 0 0 [6,9,8,7,5,4,3,0,2,1])))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4150 0 1 2 0 [0,2,3,4,6,7,8])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (DG 7 1)) (DG 2 1)))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 7) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2]))) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))
]
private theorem sl5_ok : checkNarSlice certNarTbl 11012 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10970 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 10971 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10970 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10970 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10971 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1816 1 0 0 0 [8,4,5,7,0,2,1])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 11015 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 10971 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 10541 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 42 1 0 0 0 [3,5])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10541 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])) (DG 5 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10970 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5))
]
private theorem sl7_ok : checkNarSlice certNarTbl 11020 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 10542 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 168 1 0 0 0 [7,5,4])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 10542 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 5 1)) (BP 2 (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])) (DG 5 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10971 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10970 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10971 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1542 0 1 0 0 [7,0,1,2,4,5])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 11024 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 10318 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10318 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10541 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10541 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10970 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl9_ok : checkNarSlice certNarTbl 11029 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10542 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 5) (DN (SW 1088 2 0 0 0 [4,6,3,1,2]))) (BP 2 (DR 5) (DG 7 0))) (DG 2 0))))) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10542 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 5 1)) (BP 2 (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1088 2 0 0 0 [4,6,3,1,2])) (DR 4)) (BP 2 (DG 7 0) (DR 4))) (DG 2 0))))) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10971 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1496 2 0 0 0 [4,5,8,6,0,1])) (DF 2))
]
private theorem sl10_ok : checkNarSlice certNarTbl 11034 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])) (DG 7 0)))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 7) (DF 5) (DF 6) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9]))))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 1035 1 0 0 0 [7,3,5,6,0])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (DG 7 1))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5))
]
private theorem sl11_ok : checkNarSlice certNarTbl 11037 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2])) (DG 7 0)) (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 7) (DF 5) (DF 6) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1786 1 0 0 0 [7,5,4,3,6,0,2])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)) (DG 5 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl12_ok : checkNarSlice certNarTbl 11040 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])) (DG 7 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0))) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1])))) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2])))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1069 1 0 0 0 [7,3,5,6,0])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5))
]
private theorem sl13_ok : checkNarSlice certNarTbl 11043 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 7 1)) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2])) (DG 7 0)) (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0))) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1])))) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1458 0 1 0 0 [6,0,2,7,5,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl14_ok : checkNarSlice certNarTbl 11046 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 7) (DN (SW 10535 1 2 0 0 [3,5,6,4,7,9,8,0,1,2]))) (BP 2 (DR 7) (DN (SW 3091 1 2 0 0 [3,6,4,7,9,8]))))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 3202 1 2 0 0 [3,5,6,8,0,1]))) (BP 2 (DG 6 1) (DN (SW 4395 1 0 2 0 [3,4,0,2,7,8,9])))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 6 1) (DN (SW 3207 1 0 2 0 [3,4,0,7,8,9]))))))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))
]
private theorem sl15_ok : checkNarSlice certNarTbl 11049 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10535 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])) (DG 2 1)) (BP 2 (DN (SW 3091 1 2 0 0 [3,6,4,7,9,8])) (DG 2 1)))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3202 1 2 0 0 [3,5,6,8,0,1])) (DG 2 1)) (BP 2 (DN (SW 4395 1 0 2 0 [3,4,0,2,7,8,9])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DN (SW 3207 1 0 2 0 [3,4,0,7,8,9])) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (SB (SW 201 2 0 0 0 [1,1,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10535 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 2 1)) (BP 2 (DN (SW 3202 2 1 0 0 [6,9,8,4,0,2])) (DG 2 1)))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3091 2 1 0 0 [6,8,7,3,5,4])) (DG 2 1)) (BP 2 (DN (SW 4395 1 0 2 0 [3,4,0,2,6,7,9])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DN (SW 3207 1 0 2 0 [3,4,0,6,7,9])) (DG 2 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2))
]
private theorem sl16_ok : checkNarSlice certNarTbl 11052 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 7) (DN (SW 10541 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))))) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 6 1) (DN (SW 5970 1 2 0 0 [3,5,6,4,7,9,8,1])))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10535 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])) (DG 2 1)) (BP 2 (DN (SW 3091 1 2 0 0 [3,6,4,7,9,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3202 1 2 0 0 [3,5,6,8,0,1])) (DG 2 1)) (BP 2 (DN (SW 4395 1 0 2 0 [3,4,0,2,7,8,9])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3207 1 0 2 0 [3,4,0,7,8,9])) (DG 2 1))) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DR 7) (DN (SW 10541 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 6 1) (DN (SW 5970 1 2 0 0 [3,5,6,4,7,9,8,1])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl17_ok : checkNarSlice certNarTbl 11054 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DR 6) (DN (SW 10543 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DR 6) (DN (SW 4496 2 1 0 0 [6,9,8,7,5,4,2])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 7) (DN (SW 10970 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1))
]
private theorem sl18_ok : checkNarSlice certNarTbl 11057 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 9 0) (DN (SW 10533 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 9 0) (DN (SW 2437 0 2 1 0 [0,3,2,9,6]))))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2348 0 1 2 0 [0,4,5,6,7]))) (BP 2 (DG 6 1) (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 2489 0 1 2 0 [0,2,3,5,9]))))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2348 1 0 2 0 [4,0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 2 1 0 [0,1,3,9,8,4,5]))) (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (DG 1 0)))) (SB (SW 1655 2 0 0 0 [4,6,7,5,0,2,1])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (SB (SW 185 1 0 0 0 [8,4,6,5])) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 11059 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10533 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2437 0 2 1 0 [0,3,2,9,6])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2348 0 1 2 0 [0,4,5,6,7])) (DG 3 1)) (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2348 1 0 2 0 [4,0,1,3,8])) (DG 6 1)) (BP 2 (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 2 1 0 [0,1,3,9,8,4,5])) (DN (SW 746 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))))) (DG 1 0)))) (SB (SW 1799 2 0 0 0 [4,6,7,5,0,2,1])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (SB (SW 1939 0 1 0 0 [7,0,3,1,2,8,6,5])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 11060 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 10533 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 2348 0 2 1 0 [0,7,9,8,4])) (DG 3 1)))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2437 0 1 2 0 [0,2,3,5,8])) (DG 3 1)) (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2348 2 0 1 0 [7,0,1,2,6])) (DG 6 1)) (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3095 2 1 0 0 [7,8,5,0,3,2])) (DN (SW 746 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [7,5])))) (DG 1 0))))) (DF 3) (DF 7) (DF 3)) (SB (SW 209 0 0 0 0 [0,4,0,2,1])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 11061 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10534 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 10317 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3091 1 0 2 0 [4,5,6,0,1,3]))))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4394 1 2 0 0 [4,6,7,9,0,3,1])))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 169 1 0 0 0 [7,4,6])))) (DG 1 0))))) (DF 7) (DF 3)) (SB (SW 42 2 0 0 0 [6,7])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10535 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6])))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3202 0 1 2 0 [0,1,2,6,7,8]))))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4395 0 2 1 0 [0,3,7,9,4,6,5])))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 7) (DF 3)) (SB (SW 42 2 0 0 0 [5,7])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 11062 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 10536 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6])))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3268 0 1 2 0 [0,1,2,3,6,7]))))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4396 0 2 1 0 [0,3,9,8,4,6,5])))))) (DG 1 0)))) (SB (SW 168 2 0 0 0 [4,6,7])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10537 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3332 1 0 2 0 [5,4,6,2,3,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5798 0 1 2 0 [0,1,2,3,4,5,6,8]))))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8674 0 1 2 0 [0,1,2,3,5,6,7,8,9])))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 49 1 0 0 0 [7,5])))) (DG 1 0))))) (DF 7) (DF 3)) (SB (SW 42 2 0 0 0 [6,7])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 11064 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10536 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3268 0 1 2 0 [0,1,2,3,6,7])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4396 0 2 1 0 [0,3,9,8,4,6,5])) (DN (SW 3208 0 2 1 0 [0,3,9,4,6,5])))))) (DG 1 0)))) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 1057 0 1 0 0 [0,7,3,2,6]))) (BP 1 (DR 4) (DG 6 0))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3)) (DF 8) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 9 0) (DN (SW 2437 0 2 1 0 [0,3,2,9,6]))) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2489 0 1 2 0 [0,2,3,5,9]))) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (DG 1 0)))) (SB (SW 1709 2 0 0 0 [4,6,7,5,0,2,1])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 11066 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 7) (DN (SW 2348 0 2 1 0 [0,7,9,8,4]))) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 2489 0 1 2 0 [0,2,3,5,9]))) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)))) (DG 1 0)))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (SB (SW 105 2 0 0 0 [5,6,8])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2437 0 2 1 0 [0,3,2,9,6])) (DG 3 1)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)))) (DG 1 0)))) (SB (SW 1442 2 0 0 0 [4,7,5,0,2,1])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 11068 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,7,9,8,4])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0)))) (DG 1 0)))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 159 2 0 0 0 [5,6,8])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10538 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10520 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (DG 7 1))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 3202 0 1 2 0 [0,1,2,5,6,7]))))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4393 1 2 0 0 [3,5,6,9,7,0,1])))))) (DG 1 0)))) (SB (SW 42 2 0 0 0 [5,7])) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 6) (DF 5))
]
private theorem sl26_ok : checkNarSlice certNarTbl 11070 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 10533 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,3]))))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 2437 2 1 0 0 [6,8,7,4,2]))) (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 2348 2 0 1 0 [6,0,1,2,5]))) (BP 2 (DR 6) (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 2864 2 1 0 0 [6,8,7,5,4,1]))) (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))))))) (DF 0) (DF 0) (DF 0)) (SB (SW 1654 1 0 0 0 [7,5,4,3,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 185 2 0 0 0 [4,5,7,8])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2))
]
private theorem sl27_ok : checkNarSlice certNarTbl 11072 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10540 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4203 0 1 2 0 [0,2,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (DG 7 1))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 3202 0 1 2 0 [0,1,2,5,6,7]))))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5967 0 1 2 0 [0,1,2,4,5,6,7,9])))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 6) (DF 5)) (SB (SW 42 2 0 0 0 [5,7])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,3]))) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9]))) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)))))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (SB (SW 105 2 0 0 0 [4,5,8])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2))
]
private theorem sl28_ok : checkNarSlice certNarTbl 11073 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,3])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0)))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2))
]
private theorem sl29_ok : checkNarSlice certNarTbl 11075 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10533 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2437 0 2 1 0 [0,3,2,9,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 1 2 0 [0,4,5,6,7])) (DG 3 1)) (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 1 0 2 0 [4,0,1,3,8])) (DG 6 1)) (BP 2 (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 2 1 0 [0,1,3,9,8,4,5])) (DN (SW 746 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 1853 0 1 0 0 [7,0,1,2,8,4,5])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 11076 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10532 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 1 2 0 0 [4,5,6,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1057 0 1 0 0 [0,7,3,2,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,7])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10531 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2344 0 2 1 0 [0,3,7,8,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2508 0 1 2 0 [0,1,2,3,6])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2510 0 2 1 0 [0,3,8,4,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,8])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 11077 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10534 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 10317 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3091 1 0 2 0 [4,5,6,0,1,3])))) (BS 2 (DG 3 0) (DG 6 0))) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4394 1 2 0 0 [4,6,7,9,0,3,1])))) (BS 2 (DG 3 0) (DG 6 0)))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 169 1 0 0 0 [7,4,6])) (DG 6 0))) (DG 1 0))))) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10535 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3202 0 1 2 0 [0,1,2,6,7,8])))) (BS 2 (DG 3 0) (DG 6 0))) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4395 0 2 1 0 [0,3,7,9,4,6,5])))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 11079 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 10536 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3268 0 1 2 0 [0,1,2,3,6,7])))) (BS 2 (DG 3 0) (DG 6 0))) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4396 0 2 1 0 [0,3,9,8,4,6,5])))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10537 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3332 1 0 2 0 [5,4,6,2,3,8])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5798 0 1 2 0 [0,1,2,3,4,5,6,8])))) (BS 2 (DG 3 0) (DG 6 0))) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8674 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,5])) (DG 5 0))) (DG 1 0))))) (DF 7) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 11081 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10536 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3268 0 1 2 0 [0,1,2,3,6,7])) (DG 6 1))) (BS 2 (DG 3 0) (DG 6 0))) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4396 0 2 1 0 [0,3,9,8,4,6,5])) (DN (SW 3208 0 2 1 0 [0,3,9,4,6,5])))) (DG 5 0))) (DG 1 0)))) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1057 0 1 0 0 [0,7,3,2,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 11083 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 2348 0 2 1 0 [0,7,9,8,5]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 2491 0 2 1 0 [0,3,9,4,5]))) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2864 1 0 2 0 [4,5,6,2,1,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2491 1 0 2 0 [4,5,1,7,8]))) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10776 0 2 1 0 [0,1,3,2,7,9,8,4,5,6]))) (DG 3 0)))) (DG 1 0)))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,6,8])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 11084 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DN (SW 2437 0 2 1 0 [0,3,2,9,6]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 2489 0 1 2 0 [0,2,3,5,9]))) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 746 0 1 0 0 [0,1,2,5]))) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,7]))) (DG 3 0)) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 11085 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 2348 0 2 1 0 [0,7,9,8,4]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 2489 0 1 2 0 [0,2,3,5,9]))) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 746 0 1 0 0 [0,1,2,5]))) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (DG 5 0))) (DG 1 0)))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (DF 2) (SB (SW 1957 0 2 0 0 [4,0,2,1,3,5,6,7,8])) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [5,6,8])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 11086 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,7,9,8,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2491 0 2 1 0 [0,3,9,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2864 1 0 2 0 [4,5,6,2,1,9])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2491 1 0 2 0 [4,5,1,7,8])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10776 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0)) (DG 3 0)))) (DG 1 0)))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,6,8])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 11087 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2437 0 2 1 0 [0,3,2,9,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4)) (DG 3 0)) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 11088 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,7,9,8,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0)) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 2) (SB (SW 1947 0 2 0 0 [4,0,2,1,3,6,7,8])) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [5,6,8])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10538 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10520 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (DG 7 1)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 3202 0 1 2 0 [0,1,2,5,6,7])))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4393 1 2 0 0 [3,5,6,9,7,0,1])))) (BS 2 (DG 5 0) (DG 5 0)))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 6) (DF 5))
]
private theorem sl40_ok : checkNarSlice certNarTbl 11089 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10533 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,3])))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2437 2 1 0 0 [6,8,7,4,2]))) (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1])))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 2 0 1 0 [6,0,1,2,5]))) (BP 2 (DR 6) (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9])))) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 746 0 1 0 0 [0,1,2,4]))))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2864 2 1 0 0 [6,8,7,5,4,1]))) (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (SB (SW 1795 0 1 0 0 [6,0,1,2,7,5,4])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 2) (SB (SW 1958 0 2 0 0 [3,0,2,1,4,5,6,7,8])) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl41_ok : checkNarSlice certNarTbl 11091 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10539 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2475 2 1 0 0 [6,8,7,4,3])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2475 2 0 1 0 [6,7,8,1,2])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2473 2 0 1 0 [6,7,8,1,4])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,8])) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10540 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4203 0 1 2 0 [0,2,4,5,6,7,8])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (DG 7 1)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 3202 0 1 2 0 [0,1,2,5,6,7])))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5967 0 1 2 0 [0,1,2,4,5,6,7,9])))) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 6) (DF 5)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2))
]
private theorem sl42_ok : checkNarSlice certNarTbl 11092 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,3]))) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))) (DG 5 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9]))) (DG 5 0)) (BS 2 (BP 2 (DR 6) (DN (SW 746 0 1 0 0 [0,1,2,4]))) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 2) (SB (SW 1959 0 2 0 0 [3,0,2,1,4,5,6,7,8])) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [4,5,8])) (DF 2) (DF 4) (DF 2))
]
private theorem sl43_ok : checkNarSlice certNarTbl 11094 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,3])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0)) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 2) (SB (SW 1956 2 0 0 0 [4,5,7,8,6,3,0,2,1])) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10530 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1448 0 1 0 0 [0,7,3,2,8,5])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 11095 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10541 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5970 0 2 1 0 [0,1,3,2,7,9,8,5])))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 6) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 10542 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5970 0 1 2 0 [0,1,2,3,4,5,6,7])))))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 6) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10542 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5970 0 1 2 0 [0,1,2,3,4,5,6,7])) (DG 6 1))))) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (DN (SW 1088 0 1 0 0 [7,2,8,5,6])))) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 6) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 11097 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 10317 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4394 2 1 0 0 [7,9,4,5,0,2,1]))) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 169 2 0 0 0 [4,5,7]))) (DG 3 0)) (DG 1 0))))) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DG 9 0) (DN (SW 3332 2 0 1 0 [9,7,8,3,2,6]))) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8674 0 2 1 0 [0,1,3,2,9,8,4,6,5]))) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 2 0 0 0 [4,7]))) (DG 3 0)) (DG 1 0))))) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 9) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10317 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4394 2 1 0 0 [7,9,4,5,0,2,1])) (DG 6 1)) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DN (SW 169 2 0 0 0 [4,5,7])) (DR 4)) (DG 3 0)) (DG 1 0))))) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 11100 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3332 2 0 1 0 [9,7,8,3,2,6])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8674 0 2 1 0 [0,1,3,2,9,8,4,6,5])) (DG 6 1)) (DG 3 0)))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4)) (DG 3 0)) (DG 1 0))))) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 10535 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))) (BP 2 (DR 6) (DN (SW 3202 2 0 1 0 [6,9,7,2,3,5])))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 3091 2 0 1 0 [6,7,8,0,1,2]))) (BP 2 (DR 6) (DN (SW 4395 0 1 2 0 [0,2,3,5,6,8,9])))))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 42 1 0 0 0 [3,5])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10543 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])))))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 5) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5))
]
private theorem sl47_ok : checkNarSlice certNarTbl 11103 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 10536 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 3268 2 0 1 0 [6,9,7,8,2,5])))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 3091 2 0 1 0 [6,7,8,0,1,2]))) (BP 2 (DR 6) (DN (SW 4396 0 1 2 0 [0,2,4,5,6,8,9])))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 168 1 0 0 0 [7,5,4])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10544 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 5) (DF 4) (DF 2))
]
private theorem sl48_ok : checkNarSlice certNarTbl 11106 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10536 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 3268 2 0 1 0 [6,9,7,8,2,5])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 3091 2 0 1 0 [6,7,8,0,1,2]))) (BP 2 (DR 6) (DN (SW 4396 0 1 2 0 [0,2,4,5,6,8,9])))) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 3208 0 1 2 0 [0,2,4,6,8,9])))))) (DG 1 0)))) (DF 2) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 5) (DN (SW 1057 2 0 0 0 [5,4,7,6,2]))) (BP 2 (DR 5) (DG 7 0))) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10544 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])))) (BS 2 (DG 5 0) (DG 5 0)))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DR 5) (DN (SW 1058 0 2 0 0 [0,3,2,4,7])))) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl49_ok : checkNarSlice certNarTbl 11108 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2491 0 2 1 0 [0,3,9,4,5]))) (DG 3 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2489 0 1 2 0 [0,2,3,5,9]))) (DG 3 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2491 0 2 1 0 [0,3,9,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 11110 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3088 0 1 2 0 [0,2,3,4,5,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2491 0 1 2 0 [0,2,5,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 10776 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1844 0 1 0 0 [0,7,1,3,2,5,6]))) (DG 2 0)) (DG 1 0)))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 11113 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10520 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (DG 7 1))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4393 1 2 0 0 [3,5,6,9,7,0,1]))))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 5))
]
private theorem sl52_ok : checkNarSlice certNarTbl 11115 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 2437 2 1 0 0 [6,8,7,4,2]))) (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 2864 2 1 0 0 [6,8,7,5,4,1]))) (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 1708 1 0 0 0 [7,5,4,3,6,0,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)) (DG 5 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4))
]
private theorem sl53_ok : checkNarSlice certNarTbl 11117 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))) (DG 5 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2491 0 2 1 0 [0,3,9,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10776 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DN (SW 1844 0 2 0 0 [0,4,1,2,3,8,7])) (DG 8 0)) (DG 3 0)) (DG 1 0)))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 11119 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2489 0 1 2 0 [0,2,3,5,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10520 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 7 1)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4393 1 2 0 0 [3,5,6,9,7,0,1])))) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 5))
]
private theorem sl55_ok : checkNarSlice certNarTbl 11121 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2437 2 1 0 0 [6,8,7,4,2]))) (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1])))) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 2864 2 1 0 0 [6,8,7,5,4,1]))) (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))) (DG 4 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 1797 0 1 0 0 [6,0,1,2,7,3,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl56_ok : checkNarSlice certNarTbl 11123 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 7) (DN (SW 10534 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))))) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 6 1) (DN (SW 3091 0 1 2 0 [0,1,2,3,5,6])))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 10317 2 0 1 0 [7,9,8,0,2,1,3,6,4,5]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4394 0 2 1 0 [0,2,7,9,3,6,5])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 6 0)) (BP 1 (DG 1 1) (DN (SW 169 0 0 0 0 [7,0,2])))) (DG 2 0))))) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 1395 2 0 0 0 [5,4,3,0,2,1])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 11125 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 6) (DN (SW 10538 1 0 2 0 [3,5,4,0,1,2,6,8,7,9]))))) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 6) (DN (SW 3202 1 0 2 0 [3,5,4,2,6,8])))))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 10520 1 0 2 0 [3,5,4,0,1,2,6,8,7,9]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4393 0 2 1 0 [0,2,6,9,8,3,5])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (SB (SW 42 2 0 0 0 [4,6])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (SB (SW 199 1 0 0 0 [3,7,7,5])) (DF 6) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 7) (DN (SW 2348 1 2 0 0 [3,7,9,8,1]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 2491 0 1 2 0 [0,1,5,7,8]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3088 1 2 0 0 [3,6,4,7,9,0]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10776 1 2 0 0 [3,5,6,4,7,9,8,0,1,2]))) (DG 2 0))))))) (DF 7) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl58_ok : checkNarSlice certNarTbl 11127 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2348 1 2 0 0 [3,7,9,8,1])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2491 0 1 2 0 [0,1,5,7,8])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3088 1 2 0 0 [3,6,4,7,9,0])) (DG 6 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10776 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])) (DG 9 0)) (DG 2 0))))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 159 2 0 0 0 [4,5,7])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 7) (DN (SW 10564 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 10318 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 6) (DF 3) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 11129 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 2491 0 1 2 0 [0,1,5,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10776 1 2 0 0 [3,5,6,4,7,9,8,0,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 7) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2491 0 1 2 0 [0,1,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10776 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])) (DG 9 0)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3))
]
private theorem sl60_ok : checkNarSlice certNarTbl 11131 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2491 0 1 2 0 [0,1,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10770 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DG 9 0)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10776 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,5,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2491 0 1 2 0 [0,1,5,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0)) (DG 5 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10776 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])) (DG 9 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl61_ok : checkNarSlice certNarTbl 11133 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 6 1)) (BP 2 (DN (SW 3013 0 2 1 0 [0,3,2,9,8,4])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4408 0 2 1 0 [0,1,3,2,9,5,6])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10859 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5824 0 2 1 0 [0,1,3,7,9,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,9])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8414 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DN (SW 5833 0 1 2 0 [0,1,2,3,4,5,7,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,9]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 11135 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10921 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10860 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10861 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 8415 0 2 1 0 [0,1,3,2,7,9,4,6,5])) (DN (SW 4415 0 2 1 0 [0,1,3,2,7,9,5]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 11136 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3013 0 2 1 0 [0,3,2,9,8,4])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4408 0 2 1 0 [0,1,3,2,9,5,6])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10859 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5824 0 2 1 0 [0,1,3,7,9,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8414 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DN (SW 5833 0 1 2 0 [0,1,2,3,4,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 201 1 0 0 0 [4,4,7,6])) (DN (SW 53 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 11137 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10296 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5824 0 1 2 0 [0,1,2,4,5,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10859 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DN (SW 5825 0 2 1 0 [0,1,3,2,7,8,9,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8414 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5833 0 2 1 0 [0,1,3,2,7,8,4,5])) (DN (SW 4414 0 2 1 0 [0,1,3,2,7,8,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (DL 8) (BP 1 (DN (SW 201 0 0 0 0 [0,0,7,3])) (DN (SW 53 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 11138 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10921 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10860 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10861 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8415 0 2 1 0 [0,1,3,2,7,9,4,6,5])) (DN (SW 4415 0 2 1 0 [0,1,3,2,7,9,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (DL 8) (BP 1 (DN (SW 201 0 0 0 0 [0,0,7,3])) (DN (SW 53 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 11139 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10297 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10860 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10921 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10861 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 8415 0 1 2 0 [0,1,2,3,4,5,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4413 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1799 0 1 0 0 [0,1,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 11140 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3013 2 0 1 0 [6,7,8,1,2,3])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 4408 2 0 1 0 [6,9,7,8,1,5,4])) (DG 5 1)) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10296 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8414 2 1 0 0 [6,9,8,7,3,5,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5824 2 0 1 0 [6,9,7,0,1,3,5,4])) (DN (SW 4412 2 0 1 0 [6,9,7,8,1,3,5]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10859 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 5833 2 1 0 0 [6,9,8,7,3,5,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5825 2 1 0 0 [6,9,8,7,3,5,4,1])) (DN (SW 4414 2 1 0 0 [6,9,8,7,3,5,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 201 1 0 0 0 [3,3,7,5])) (DN (SW 53 1 0 0 0 [3,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 201 1 0 0 0 [3,3,7,5])) (DN (SW 53 1 0 0 0 [3,5]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 11141 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10297 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10921 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10860 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 8415 2 1 0 0 [6,9,8,7,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10861 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4415 2 1 0 0 [6,9,8,7,5,4,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1545 1 0 0 0 [7,4,5,3,6,1])) (DN (SW 179 1 0 0 0 [7,4,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1529 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl69_ok : checkNarSlice certNarTbl 11142 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10859 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5824 0 2 1 0 [0,1,3,7,9,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8414 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DN (SW 5833 0 1 2 0 [0,1,2,3,4,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,9]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 201 1 0 0 0 [4,4,7,6])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 4) (BP 0 (BS 2 (BP 2 (DN (SW 201 0 0 0 0 [0,0,4,2])) (DN (SW 53 2 0 0 0 [6,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 11143 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10921 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10860 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10861 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8415 0 2 1 0 [0,1,3,2,7,9,4,6,5])) (DN (SW 4415 0 2 1 0 [0,1,3,2,7,9,5]))) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DN (SW 1799 0 2 0 0 [0,1,2,3,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DN (SW 201 0 0 0 0 [0,0,7,3])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 11144 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10296 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8414 2 1 0 0 [6,9,8,7,3,5,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5824 2 0 1 0 [6,9,7,0,1,3,5,4])) (DN (SW 4412 2 0 1 0 [6,9,7,8,1,3,5]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10859 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 5833 2 1 0 0 [6,9,8,7,3,5,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5825 2 1 0 0 [6,9,8,7,3,5,4,1])) (DN (SW 4414 2 1 0 0 [6,9,8,7,3,5,1]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 201 0 0 0 0 [0,0,3,2])) (DN (SW 53 2 0 0 0 [5,7]))) (DL 4)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 201 1 0 0 0 [3,3,7,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 201 1 0 0 0 [3,3,7,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 11145 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10297 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10921 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10860 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 8415 2 1 0 0 [6,9,8,7,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10861 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4415 2 1 0 0 [6,9,8,7,5,4,1]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1545 1 0 0 0 [7,4,5,3,6,1])) (DN (SW 179 1 0 0 0 [7,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1529 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 201 0 0 0 0 [0,0,3,2])) (DN (SW 53 2 0 0 0 [5,7]))) (DL 4)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 11146 sl73 = true := rfl

private def st_11147 : NState := [(NF [0] [] [0] [0,1] 6 1),(NF [0,1,0] [[0,1],[0]] [] [] 7 7),(NF [0,2,0] [[0,1],[0]] [] [] 7 7),(NF [1] [] [0,1] [0,1] 6 1),(NF [1,0,1] [[0],[0,1]] [] [] 7 7),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0,1] 6 1),(NF [2,0,2] [[0],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t1 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3013 1 2 0 0 [3,6,4,9,8,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4408 1 2 0 0 [3,5,6,4,9,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10296 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DN (SW 10859 2 0 1 0 [7,9,8,0,2,1,3,6,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8414 1 0 2 0 [3,5,4,6,0,1,7,8,9])) (DN (SW 5833 1 0 2 0 [3,5,4,6,0,1,7,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5824 1 2 0 0 [3,5,6,7,9,0,1,2])) (DN (SW 5825 1 0 2 0 [3,5,4,6,0,1,2,9]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4412 1 2 0 0 [3,5,6,4,9,0,1])) (DN (SW 4414 1 0 2 0 [3,5,4,6,0,1,9]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DN (SW 201 0 0 0 0 [0,0,7,2])) (DN (SW 53 1 0 0 0 [3,6]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 201 0 0 0 0 [0,0,3,1])) (DN (SW 201 0 0 0 0 [0,0,3,1]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t1_ok : checkNarTree certNarTbl st_11147 1 t1 = true := rfl
private def t0 : NarTree := FR 0 t1 (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)
private theorem t0_ok : checkNarTree certNarTbl st_11147 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_11147_ok : ∃ st tr, certNarTbl.get 11147 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_11147) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 10538 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (BP 2 (DR 7) (DN (SW 3202 2 1 0 0 [7,9,8,5,0,3]))))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 10520 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (BP 2 (DG 6 1) (DN (SW 4393 1 0 2 0 [4,5,0,1,3,7,9]))))))))) (SB (SW 42 0 0 0 0 [0,3])) (DF 7) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 7)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 2 0 0 0 [5,1,1,7])) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 9 0) (DN (SW 10540 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (BP 2 (DG 9 0) (DN (SW 4203 1 2 0 0 [4,6,9,7,0,2,3]))))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3202 1 2 0 0 [4,5,6,7,0,2]))) (BP 2 (DG 6 1) (DN (SW 5967 1 2 0 0 [4,5,6,9,7,0,2,1]))))))))) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (SB (SW 42 0 0 0 0 [0,3])) (DF 9) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 11148 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10540 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1)) (BP 2 (DN (SW 4203 1 2 0 0 [4,6,9,7,0,2,3])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3202 1 2 0 0 [4,5,6,7,0,2])) (DG 3 1)) (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,9,7,0,2,1])) (DG 3 1)))))))) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10564 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 10318 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10969 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 4150 2 1 0 0 [7,8,6,5,0,3,2]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (SB (SW 42 0 0 0 0 [0,2])) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 11150 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 10520 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4393 2 0 1 0 [7,8,0,1,2,4,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 7) (DN (SW 3202 2 1 0 0 [7,9,8,4,0,3]))) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 2 1 0 0 [7,9,8,5,4,0,3,1]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 42 0 0 0 0 [0,2])) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10520 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4393 2 0 1 0 [7,8,0,1,2,4,5])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 11153 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 10534 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,9,7]))))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2])))))))) (DF 0) (DF 0)) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 1187 0 1 0 0 [6,0,7,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 10537 2 1 0 0 [6,9,8,7,5,4,3,0,2,1]))) (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2]))))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))))))) (DF 0) (DF 0)) (SB (SW 1656 1 0 0 0 [7,5,4,3,6,0,2])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4))
]
private theorem sl77_ok : checkNarSlice certNarTbl 11156 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2]))) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)))))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)))))) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (SB (SW 42 0 0 0 0 [0,2])) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10969 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 4150 2 1 0 0 [7,8,6,5,0,3,2])))) (DG 2 1)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 11158 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 3202 2 1 0 0 [7,9,8,4,0,3]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 2 1 0 0 [7,9,8,5,4,0,3,1]))) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10537 2 1 0 0 [6,9,8,7,5,4,3,0,2,1]))) (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])))) (DG 2 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))) (DR 0))))) (DF 0) (DF 0)) (SB (SW 1417 0 1 0 0 [6,0,2,7,5,4])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2]))) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0)) (DG 2 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)) (DR 0))))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))
]
private theorem sl79_ok : checkNarSlice certNarTbl 11161 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10970 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 10971 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10971 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1815 0 1 0 0 [7,0,1,2,4,4,5])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 11164 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 10541 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (SB (SW 42 1 0 0 0 [3,5])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 10542 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (SB (SW 168 1 0 0 0 [7,5,4])) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10542 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (BP 2 (DR 6) (DN (SW 5970 2 0 1 0 [6,9,7,8,0,1,2,5])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DR 5) (DN (SW 1088 2 0 0 0 [4,6,3,1,2]))) (BP 2 (DR 5) (DG 7 0))))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 5983 0 2 1 0 [0,1,3,7,9,8,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 2 0 0 0 [1,5,7])) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 11168 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9]))))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 1016 1 0 0 0 [7,3,5,0,6])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))))) (DL 0)))) (DF 0) (DF 0)) (SB (SW 1191 0 1 0 0 [6,0,2,7,5,4])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl82_ok : checkNarSlice certNarTbl 11172 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])))) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2])))) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1396 0 1 0 0 [0,6,2,7,3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])))) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (SB (SW 1418 0 1 0 0 [6,0,2,7,5,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl83_ok : checkNarSlice certNarTbl 11175 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 7) (DN (SW 10535 1 2 0 0 [3,5,6,4,7,9,8,0,1,2]))) (BP 2 (DR 7) (DN (SW 3091 1 2 0 0 [3,6,4,7,9,8]))))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 3202 1 2 0 0 [3,5,6,8,0,1]))) (BP 2 (DG 6 1) (DN (SW 4395 1 0 2 0 [3,4,0,2,7,8,9]))))))))) (SB (SW 42 0 0 0 0 [0,2])) (DF 7) (DF 7) (DF 2) (DF 7) (DF 2) (DF 7) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,4])) (DF 0) (DF 0)) (SB (SW 42 0 0 0 0 [0,1])) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl84_ok : checkNarSlice certNarTbl 11178 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 9 0) (DN (SW 10533 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 9 0) (DN (SW 2437 0 2 1 0 [0,3,2,9,6]))))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2348 0 1 2 0 [0,4,5,6,7]))) (BP 2 (DG 6 1) (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5]))))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2348 1 0 2 0 [4,0,1,3,8]))) (BP 2 (DG 3 1) (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 2 1 0 [0,1,3,9,8,4,5]))) (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (SB (SW 1653 2 0 0 0 [4,6,7,5,0,2,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 185 0 0 0 0 [7,0,3,1])) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9)) (SB (SW 1885 1 2 0 0 [0,2,3,4,1,6,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 11181 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10533 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2437 0 2 1 0 [0,3,2,9,6])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2348 0 1 2 0 [0,4,5,6,7])) (DG 3 1)) (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2348 1 0 2 0 [4,0,1,3,8])) (DG 6 1)) (BP 2 (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 2 1 0 [0,1,3,9,8,4,5])) (DN (SW 746 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))))))) (SB (SW 1798 2 0 0 0 [4,6,7,5,0,2,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (SB (SW 1948 0 1 0 0 [7,0,3,1,2,8,6,5])) (DF 9) (DF 3) (SB (SW 199 0 0 0 0 [0,7,7,1])) (DF 3) (DF 9) (DF 9)) (SB (SW 1886 1 2 0 0 [0,2,3,4,1,6,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 11182 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 10536 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6]))))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3268 0 1 2 0 [0,1,2,3,6,7]))))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4396 0 2 1 0 [0,3,9,8,4,6,5]))))))))) (SB (SW 168 2 0 0 0 [4,6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (SB (SW 199 0 0 0 0 [0,7,7,1])) (DF 9) (DF 3)) (SB (SW 168 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10536 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 3091 0 1 2 0 [0,2,3,4,5,6])) (DG 3 1)))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3268 0 1 2 0 [0,1,2,3,6,7])) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4396 0 2 1 0 [0,3,9,8,4,6,5])) (DN (SW 3208 0 2 1 0 [0,3,9,4,6,5]))))))))) (DF 3) (SB (SW 199 0 0 0 0 [0,7,7,1])) (DF 3) (DF 3) (DF 9) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DN (SW 1057 0 1 0 0 [0,7,3,2,6]))) (BP 1 (DR 4) (DG 6 0)))) (BP 0 (DR 0) (DG 3 0))))) (DF 3)) (DF 8) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 11183 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 9 0) (DN (SW 2437 0 2 1 0 [0,3,2,9,6]))) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5]))) (DG 3 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (SB (SW 1710 2 0 0 0 [4,6,7,5,0,2,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (SB (SW 1887 1 2 0 0 [0,2,3,4,1,6,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2437 0 2 1 0 [0,3,2,9,6])) (DG 3 1)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)) (DG 3 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3095 1 2 0 0 [4,6,9,0,2,3])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))))))) (SB (SW 1443 2 0 0 0 [4,7,5,0,2,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 1638 1 2 0 0 [0,2,3,4,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 11185 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,3]))) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9]))) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))))))) (SB (SW 1658 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (SB (SW 105 2 0 0 0 [4,5,8])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,3])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0))))))) (SB (SW 1659 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl89_ok : checkNarSlice certNarTbl 11187 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,3]))) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9]))) (DG 5 0)) (BS 2 (BP 2 (DR 6) (DN (SW 746 0 1 0 0 [0,1,2,4]))) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 4 0)))))) (SB (SW 1801 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 4) (SB (SW 1950 0 2 0 0 [3,2,1,4,5,6,7,8])) (DF 4) (DF 2) (SB (SW 105 2 0 0 0 [4,5,8])) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,3])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0)) (DG 4 0)))))) (SB (SW 1802 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 4) (SB (SW 1896 2 0 0 0 [4,5,7,8,6,3,2,1])) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 2) (DF 4) (DF 4))
]
private theorem sl90_ok : checkNarSlice certNarTbl 11189 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3088 0 1 2 0 [0,2,3,4,5,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 10776 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1844 0 1 0 0 [0,7,1,3,2,5,6]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 11191 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0))) (DG 2 0))))) (SB (SW 1280 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))))) (SB (SW 1281 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3088 0 2 1 0 [0,3,2,7,9,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10776 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0)) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1844 0 2 0 0 [0,4,1,2,3,8,7])) (DG 8 0)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 11194 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0)) (DG 4 0)) (DG 2 0))))) (SB (SW 1444 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3095 0 1 2 0 [0,2,4,6,7,8]))) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 4 0)) (DG 2 0))))) (SB (SW 1445 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10646 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 51 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10643 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 11197 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10668 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3333 1 0 2 0 [5,4,6,2,3,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10665 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10662 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10666 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1470 0 1 0 0 [0,7,3,2,8,5])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10667 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 11201 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10746 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,9,4,5]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,7]))) (DL 1))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1828 2 1 0 0 [4,7,5,6,0,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 179 1 0 0 0 [0,2,1]))) (DG 3 0))))))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl95_ok : checkNarSlice certNarTbl 11205 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1828 2 1 0 0 [4,7,5,6,0,2,1])) (DN (SW 51 2 0 0 0 [4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,2,1])) (DN (SW 51 2 0 0 0 [4,5]))) (DG 3 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 170 0 0 0 0 [0,6,1]))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl96_ok : checkNarSlice certNarTbl 11207 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 51 0 0 0 0 [0,3]))))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 172 2 0 0 0 [5,1,7])) (DN (SW 170 2 0 0 0 [5,1,7]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,7]))) (DL 1))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2))
]
private theorem sl97_ok : checkNarSlice certNarTbl 11208 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1828 2 1 0 0 [4,7,5,6,0,2,1]))) (DG 3 0))))))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5750 1 0 2 0 [4,5,6,0,1,3,7,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1688 0 2 0 0 [0,4,1,2,3,8,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 51 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9))
]
private theorem sl98_ok : checkNarSlice certNarTbl 11210 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10737 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1828 0 2 0 0 [0,1,2,3,4,7,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 172 1 0 0 0 [2,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 170 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9))
]
private theorem sl99_ok : checkNarSlice certNarTbl 11212 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10746 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,9,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,7]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9))
]
private theorem sl100_ok : checkNarSlice certNarTbl 11213 sl100 = true := rfl

private def st_11214 : NState := [(NF [0] [] [0,1] [] 2 1),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0] 2 2),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0] 2 2),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t3 : NarTree := (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1])) (DN (SW 4412 2 0 1 0 [6,9,7,8,1,3,5]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1687 2 0 0 0 [4,4,8,7,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7]))) (DL 4)) (BS 2 (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1823 1 2 0 0 [1,0,2,3,4,7,5])) (DN (SW 51 2 0 0 0 [4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 51 1 0 0 0 [1,2])) (DN (SW 51 1 0 0 0 [1,2]))) (DG 3 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
private theorem t3_ok : checkNarTree certNarTbl st_11214 4 t3 = true := rfl
private def t2 : NarTree := FR 2 t3 (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))
private theorem t2_ok : checkNarTree certNarTbl st_11214 0 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private theorem st_11214_ok : ∃ st tr, certNarTbl.get 11214 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_11214) (tr := t2) rfl (checkNarRoot_of rfl t2_ok)

private def sl101 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1867 2 0 0 0 [5,4,8,7,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1823 1 2 0 0 [1,0,2,3,4,7,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 1 0 0 0 [1,2]))) (DG 3 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9))
]
private theorem sl101_ok : checkNarSlice certNarTbl 11215 sl101 = true := rfl

private def st_11216 : NState := [(NF [0] [] [0,1] [] 2 1),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0] 2 2),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t5 : NarTree := (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1828 2 1 0 0 [4,7,5,6,0,2,1])) (DN (SW 51 2 0 0 0 [4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,2,1])) (DN (SW 51 2 0 0 0 [4,5]))) (DG 3 0))) (DL 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 170 0 0 0 0 [0,6,1]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))))
private theorem t5_ok : checkNarTree certNarTbl st_11216 2 t5 = true := rfl
private def t4 : NarTree := FR 1 t5 (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7]))) (DL 4)) (BS 2 (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)))
private theorem t4_ok : checkNarTree certNarTbl st_11216 0 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private theorem st_11216_ok : ∃ st tr, certNarTbl.get 11216 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_11216) (tr := t4) rfl (checkNarRoot_of rfl t4_ok)

private def sl102 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1828 2 1 0 0 [4,7,5,6,0,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 179 1 0 0 0 [0,2,1]))) (DG 3 0))) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,7]))) (DL 1))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1688 0 2 0 0 [0,4,1,2,3,8,7])))
]
private theorem sl102_ok : checkNarSlice certNarTbl 11217 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 172 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1823 1 2 0 0 [1,0,2,3,4,7,5])) (DN (SW 51 2 0 0 0 [4,5]))) (DG 3 0))) (DL 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 170 0 0 0 0 [0,6,1]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1687 2 0 0 0 [4,4,8,7,6,1,2])))
]
private theorem sl103_ok : checkNarSlice certNarTbl 11219 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1823 1 2 0 0 [1,0,2,3,4,7,5]))) (DG 3 0))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1867 2 0 0 0 [5,4,8,7,6,1,2]))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1828 2 1 0 0 [4,7,5,6,0,2,1]))) (DG 3 0))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5750 0 1 2 0 [0,1,2,3,5,6,7,9]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1868 1 2 0 0 [2,0,4,3,5,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 172 1 0 0 0 [2,0,4]))) (DL 1))) (DL 0))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl104_ok : checkNarSlice certNarTbl 11221 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10746 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10746 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1868 0 2 0 0 [0,4,1,2,3,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl105_ok : checkNarSlice certNarTbl 11224 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 8) (SB (SW 1867 0 2 0 0 [4,0,2,1,3,7,8])) (DF 5) (DF 2) (SB (SW 159 2 0 0 0 [5,6,8])) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 746 0 1 0 0 [0,1,2,5]))) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (SB (SW 1868 0 2 0 0 [4,0,2,1,3,7,8])) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 11228 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0)) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 8) (SB (SW 1688 2 0 0 0 [4,5,7,8,6,2,1])) (DF 4) (DF 2) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 2) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 159 2 0 0 0 [5,6,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 11231 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,4,5,6,9])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4392 0 1 2 0 [0,2,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10753 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10754 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10755 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 11234 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10756 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10757 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10758 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10759 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10760 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 11239 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10761 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1939 0 1 0 0 [0,7,1,3,2,4,5,6])) (DR 4)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10762 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10763 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10764 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10765 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl110_ok : checkNarSlice certNarTbl 11244 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10766 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10767 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10768 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10769 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10776 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1844 0 2 0 0 [0,4,1,2,3,8,7])) (DG 8 0)) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 11249 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10776 0 2 1 0 [0,1,3,2,7,9,8,4,5,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1844 0 2 0 0 [0,4,1,2,3,8,7]))) (DG 3 0))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10770 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 11254 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2])) (DG 8 0)) (DL 4))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10777 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 11259 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10778 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10779 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10780 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10781 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10782 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl114_ok : checkNarSlice certNarTbl 11264 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 9 0)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10784 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10785 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10790 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10791 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 11270 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10792 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1957 0 1 0 0 [0,7,1,3,2,4,8,5,6])) (DR 4)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10793 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10794 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10795 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10796 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl116_ok : checkNarSlice certNarTbl 11275 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10797 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DR 3)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10798 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10799 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10800 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10801 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1958 0 2 0 0 [0,3,1,2,5,4,6,8,7])) (DR 4)) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl117_ok : checkNarSlice certNarTbl 11280 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10802 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 1956 2 0 0 0 [4,4,8,7,6,0,3,1,2]))) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10803 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1959 0 2 0 0 [0,3,1,2,5,4,6,8,7])) (DR 4)) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10804 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10805 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10806 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl118_ok : checkNarSlice certNarTbl 11285 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10807 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10808 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10809 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10810 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10811 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl119_ok : checkNarSlice certNarTbl 11290 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10812 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10813 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10814 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10815 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10816 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10817 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 11296 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10818 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10819 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10820 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10821 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1948 0 1 0 0 [0,7,1,3,2,4,5,6])) (DR 4)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10822 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 11302 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10823 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10824 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10825 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10826 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10827 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10828 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 11307 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10829 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10830 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10831 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10832 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10833 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10834 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 11313 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10835 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10836 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10837 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1960 0 1 0 0 [0,7,1,3,2,4,8,5,6])) (DR 4)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10838 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10839 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 11319 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10840 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10841 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10842 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10843 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10844 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1949 0 1 0 0 [0,7,1,3,2,8,5,6]))) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 11324 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10845 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10846 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 1896 2 0 0 0 [4,4,8,7,6,0,1,2]))) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10847 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1950 0 2 0 0 [0,1,2,5,4,6,8,7])) (DR 4)) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10848 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10849 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl126_ok : checkNarSlice certNarTbl 11329 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10850 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10851 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10852 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10853 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10854 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10855 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl127_ok : checkNarSlice certNarTbl 11334 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0)) (DG 5 0))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 2) (SB (SW 1687 0 2 0 0 [0,0,2,1,3,7,8])) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0)))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 159 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10776 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 9 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1844 0 2 0 0 [0,4,1,2,3,8,7])) (DG 8 0)) (DG 3 0)) (DG 1 0)) (DL 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl128_ok : checkNarSlice certNarTbl 11340 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10909 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (BP 1 (DG 2 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 1878 1 2 0 0 [0,1,2,3,4,6,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2))
]
private theorem sl129_ok : checkNarSlice certNarTbl 11343 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10297 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10860 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10921 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10861 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 8415 0 1 2 0 [0,1,2,3,4,5,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4413 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,9]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1799 0 1 0 0 [0,1,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7])) (DN (SW 1529 2 1 0 0 [5,1,6,0,3,2]))) (DL 1)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2))
]
private theorem sl130_ok : checkNarSlice certNarTbl 11346 sl130 = true := rfl

private def st_11347 : NState := [(NF [0] [] [0,1] [0,1] 6 1),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0,1] 6 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0,1] 6 1),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t7 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10859 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5824 0 2 1 0 [0,1,3,7,9,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8414 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DN (SW 5833 0 1 2 0 [0,1,2,3,4,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 201 1 0 0 0 [4,4,7,6])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 201 0 0 0 0 [0,0,4,2])) (DN (SW 53 2 0 0 0 [6,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5))))
private theorem t7_ok : checkNarTree certNarTbl st_11347 1 t7 = true := rfl
private def t6 : NarTree := FR 0 t7 (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 201 1 0 0 0 [2,2,0,3])) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1)) (BS 2 (BP 2 (DN (SW 53 1 0 0 0 [2,3])) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t6_ok : checkNarTree certNarTbl st_11347 0 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private theorem st_11347_ok : ∃ st tr, certNarTbl.get 11347 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_11347) (tr := t6) rfl (checkNarRoot_of rfl t6_ok)

private def st_11348 : NState := [(NF [0] [] [0,1] [0,1] 6 1),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0,1] 6 1),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t9 : NarTree := (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10921 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10860 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10861 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8415 0 2 1 0 [0,1,3,2,7,9,4,6,5])) (DN (SW 4415 0 2 1 0 [0,1,3,2,7,9,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1799 0 2 0 0 [0,1,2,3,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 201 0 0 0 0 [0,0,7,3])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6))))
private theorem t9_ok : checkNarTree certNarTbl st_11348 1 t9 = true := rfl
private def t8 : NarTree := FR 0 t9 (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1545 2 1 0 0 [1,7,5,6,0,3])) (DN (SW 179 2 0 0 0 [1,7,5]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1529 1 2 0 0 [2,0,4,1,7,5])) (DN (SW 179 2 0 0 0 [1,7,5]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))
private theorem t8_ok : checkNarTree certNarTbl st_11348 0 t8 = true := checkNarTree_freeze_fast_of rfl t9_ok rfl
private theorem st_11348_ok : ∃ st tr, certNarTbl.get 11348 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_11348) (tr := t8) rfl (checkNarRoot_of rfl t8_ok)

private def sl131 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5824 0 2 1 0 [0,1,3,7,9,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8414 0 1 2 0 [0,1,2,3,4,5,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))
]
private theorem sl131_ok : checkNarSlice certNarTbl 11349 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10296 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10859 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8414 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5833 0 2 1 0 [0,1,3,2,7,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 2 0 0 0 [5,5,4,7]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 201 2 0 0 0 [5,5,1,6]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 201 2 0 0 0 [5,5,1,6]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))
]
private theorem sl132_ok : checkNarSlice certNarTbl 11350 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10860 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8415 0 2 1 0 [0,1,3,2,7,9,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1799 0 2 0 0 [0,1,2,3,4,7,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 2 1 0 0 [1,7,5,6,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1529 1 2 0 0 [2,0,4,1,7,5]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9))
]
private theorem sl133_ok : checkNarSlice certNarTbl 11351 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10921 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,9,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))
]
private theorem sl134_ok : checkNarSlice certNarTbl 11352 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10296 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5824 2 0 1 0 [6,9,7,0,1,3,5,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10859 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5825 2 1 0 0 [6,9,8,7,3,5,4,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 201 0 0 0 0 [0,0,3,2]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 1 0 0 0 [1,1,0,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 1 0 0 0 [1,2]))) (DG 3 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl135_ok : checkNarSlice certNarTbl 11353 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10297 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10921 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10860 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10861 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1799 2 1 0 0 [4,7,5,6,0,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 179 1 0 0 0 [0,2,1]))) (DG 3 0))) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 201 0 0 0 0 [0,0,3,2]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 53 0 0 0 0 [0,2]))) (DL 4))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8414 0 1 2 0 [0,1,2,3,4,5,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl136_ok : checkNarSlice certNarTbl 11354 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10296 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10859 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 201 1 0 0 0 [1,1,0,2]))) (DG 3 0))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10297 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10860 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1799 2 1 0 0 [4,7,5,6,0,2,1]))) (DG 3 0))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10296 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5824 1 2 0 0 [3,5,6,7,9,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1))) (DL 0))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl137_ok : checkNarSlice certNarTbl 11356 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10910 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 7)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10911 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10912 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1853 0 1 0 0 [0,7,3,2,4,8,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10913 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10914 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 11359 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10915 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10916 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DR 4)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10917 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1947 0 1 0 0 [0,7,1,3,2,8,5,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10918 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10919 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl139_ok : checkNarSlice certNarTbl 11364 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10920 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10921 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11135 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 1463 0 2 0 0 [4,0,1,3,5,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11136 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11137 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1467 0 2 0 0 [4,1,3,5,6,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 11369 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11138 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11139 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11140 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 11141 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (SB (SW 1478 2 0 0 0 [5,8,6,0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 11142 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11143 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 11374 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11144 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 11145 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 11146 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 11147 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1470 1 2 0 0 [0,2,4,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11205 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11206 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl142_ok : checkNarSlice certNarTbl 11380 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 11207 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 11208 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11209 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11210 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DR 6)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11211 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1688 0 2 0 0 [0,4,1,2,3,8,7])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 11386 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11212 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11213 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 11214 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 1687 2 0 0 0 [4,4,8,7,6,1,2]))) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11215 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1867 2 0 0 0 [5,4,8,7,6,1,2])) (DR 4)) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 11216 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl144_ok : checkNarSlice certNarTbl 11391 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11217 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11218 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11219 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 11220 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11221 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11222 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl145_ok : checkNarSlice certNarTbl 11396 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11223 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1868 1 2 0 0 [2,0,4,3,5,8,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11224 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11225 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11226 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11227 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl146_ok : checkNarSlice certNarTbl 11402 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11228 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11346 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11347 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 11348 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11349 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11350 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl147_ok : checkNarSlice certNarTbl 11407 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11351 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11352 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11353 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11354 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11355 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11356 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl148_ok : checkNarSlice certNarTbl 11413 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11357 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11358 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 11370 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 11419 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 1) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 362 3 0 0 0 [2,3,0])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (SB (SW 445 3 0 0 0 [2,3,0]))) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 11425 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 1) (DL 2)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 3 1) (DL 2)) (DG 0 1)) (BP 1 (BS 3 (DG 3 1) (DL 2)) (DG 0 1)))) (DL 0))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 303 0 1 0 0 [2,0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 303 0 1 0 0 [2,0,3]))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 285 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 285 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 506 0 2 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 11429 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 1) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 1) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 3 1))) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (DG 3 1) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl152_ok : checkNarSlice certNarTbl 11434 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (DG 2 0))))) (BP 0 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 1) (DG 2 0))))) (BP 0 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (DG 2 0))))) (BP 0 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))) (SB (SW 492 0 2 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 1) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 1) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 506 0 2 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 11440 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 3 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 3 (DG 3 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 3 (DG 3 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0))) (BP 1 (BS 3 (DG 3 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (SB (SW 491 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (BP 3 (DG 3 0) (DG 2 1)) (DG 2 0))) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (BP 3 (DG 3 0) (DG 3 0)) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 3 1) (DG 2 0))))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 11445 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 3 0))) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 3 0))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 1) (DG 2 1)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 0) (DG 2 0)) (BP 3 (DG 2 0) (DG 2 0))) (BS 3 (DG 3 1) (BP 3 (DG 2 0) (DG 2 0)))) (BP 1 (BS 3 (BP 3 (DG 2 0) (DG 2 0)) (BP 3 (DG 2 0) (DG 2 0))) (BS 3 (DG 3 1) (BP 3 (DG 2 0) (DG 2 0))))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 1) (DG 2 1)) (BS 3 (DG 2 1) (DG 2 1))))))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 3 0))) (DR 0))))) (DF 0) (DF 1) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (DG 2 0))))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl155_ok : checkNarSlice certNarTbl 11449 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2101 1 2 3 0 [0,1,2,3])) (SB (SW 2101 1 2 3 0 [0,1,2,3])) (DF 0) (DF 0) (SB (SW 2101 1 2 3 0 [0,1,2,3])) (DF 0) (SB (SW 2101 1 2 3 0 [0,1,2,3])) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 309 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 1) (DF 0) (SB (SW 283 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 2 1)) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 312 2 1 0 0 [1,0,2])) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 11452 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 1) (DG 2 0))) (BP 1 (DG 0 1) (BS 3 (DG 3 1) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 11456 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 1) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 328 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 11461 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 0))))) (DF 0) (SB (SW 444 1 2 0 0 [0,1,2])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 11466 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 1)))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1968 1 2 3 0 [0,2,3])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 1) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 309 2 1 0 0 [1,3,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 212 1 3 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl160_ok : checkNarSlice certNarTbl 11471 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 11477 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 2 0)) (BS 3 (DG 4 1) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 447 3 0 0 0 [3,4,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 251 3 0 0 0 [2,4,0])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (SB (SW 447 3 0 0 0 [2,4,0]))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 4) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 1) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 0) (DF 4) (DF 0) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 3 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl162_ok : checkNarSlice certNarTbl 11481 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DL 0))) (SB (SW 509 0 2 0 0 [2,1,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 3 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 418 1 2 0 0 [0,1,3])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DG 1 0) (DG 1 0)))))) (SB (SW 446 1 2 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 494 0 3 0 0 [1,2,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 11484 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (DG 2 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 3 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 3 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 3 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 3 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 2 0)) (DG 2 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 2 0)) (BP 3 (DG 2 0) (DG 2 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 2 0)) (BP 3 (DG 2 0) (DG 2 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 2 0)) (BP 3 (DG 2 0) (DG 2 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 2 0)) (BP 3 (DG 2 0) (DG 2 0))) (DG 1 1))) (DG 0 1)))))) (SB (SW 413 1 3 0 0 [0,3,2])) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 0) (DG 3 0)) (BP 3 (DG 2 0) (DG 2 0))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)),
  (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 0) (DG 4 0)) (DG 3 1)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 0) (DG 4 0)) (BP 3 (DG 3 0) (DG 4 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 0) (DG 4 0)) (BP 3 (DG 3 0) (DG 4 0))) (DG 1 1)))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 0) (DG 3 0)) (DG 3 1)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 0) (DG 3 0)) (BP 3 (DG 3 0) (DG 3 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 0) (DG 3 0)) (BP 3 (DG 3 0) (DG 3 0))) (DG 1 1)))))) (SB (SW 218 3 1 0 0 [3,2])) (DF 3) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 0) (DG 4 0)) (BP 3 (DG 3 0) (DG 3 0))) (DR 1)) (DL 1)))) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl164_ok : checkNarSlice certNarTbl 11487 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 1) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 3) (DF 3) (DF 0) (DF 0) (DF 3) (DF 3) (DF 3) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))))))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 3) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 1) (DG 3 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 214 0 2 0 0 [4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)) (SB (SW 322 0 2 0 0 [3,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 11489 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 389 0 2 0 0 [4,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 4 1) (DG 3 0)) (BS 3 (DG 3 0) (DG 3 0))) (DG 1 0))))))) (SB (SW 389 0 2 0 0 [4,1,3])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 1) (DG 3 1)) (BS 3 (DG 3 1) (DG 3 1))) (DG 1 0))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (SB (SW 323 0 2 0 0 [3,1,4])) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))))) (SB (SW 325 0 2 0 0 [4,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (SB (SW 233 0 3 0 0 [3,2,4])) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 11493 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 4 1) (DG 3 0))) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (SB (SW 233 0 2 0 0 [4,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (SB (SW 393 0 3 0 0 [2,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 3 1) (DG 2 0))) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (SB (SW 447 3 0 0 0 [2,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 377 2 0 0 0 [4,3,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 3 1))) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 11497 sl167 = true := rfl

theorem nar_part22_ok : ∀ i, 11000 ≤ i → i < 11500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 11181
  · 
    by_cases h1 : i < 11094
    · 
      by_cases h2 : i < 11061
      · 
        by_cases h3 : i < 11034
        · 
          by_cases h4 : i < 11012
          · 
            by_cases h5 : i < 11006
            · 
              by_cases h6 : i < 11003
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 11003; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 11006; omega)
            · 
              by_cases h7 : i < 11008
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 11008; omega)
              · 
                by_cases h8 : i < 11010
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 11010; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 11012; omega)
          · 
            by_cases h9 : i < 11020
            · 
              by_cases h10 : i < 11015
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 11015; omega)
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 11020; omega)
            · 
              by_cases h11 : i < 11024
              · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 11024; omega)
              · 
                by_cases h12 : i < 11029
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 11029; omega)
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 11034; omega)
        · 
          by_cases h13 : i < 11049
          · 
            by_cases h14 : i < 11040
            · 
              by_cases h15 : i < 11037
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 11037; omega)
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 11040; omega)
            · 
              by_cases h16 : i < 11043
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 11043; omega)
              · 
                by_cases h17 : i < 11046
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 11046; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 11049; omega)
          · 
            by_cases h18 : i < 11057
            · 
              by_cases h19 : i < 11052
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 11052; omega)
              · 
                by_cases h20 : i < 11054
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 11054; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 11057; omega)
            · 
              by_cases h21 : i < 11059
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 11059; omega)
              · 
                by_cases h22 : i < 11060
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 11060; omega)
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 11061; omega)
      · 
        by_cases h23 : i < 11079
        · 
          by_cases h24 : i < 11070
          · 
            by_cases h25 : i < 11064
            · 
              by_cases h26 : i < 11062
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 11062; omega)
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 11064; omega)
            · 
              by_cases h27 : i < 11066
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 11066; omega)
              · 
                by_cases h28 : i < 11068
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 11068; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 11070; omega)
          · 
            by_cases h29 : i < 11075
            · 
              by_cases h30 : i < 11072
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 11072; omega)
              · 
                by_cases h31 : i < 11073
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 11073; omega)
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 11075; omega)
            · 
              by_cases h32 : i < 11076
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 11076; omega)
              · 
                by_cases h33 : i < 11077
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 11077; omega)
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 11079; omega)
        · 
          by_cases h34 : i < 11086
          · 
            by_cases h35 : i < 11083
            · 
              by_cases h36 : i < 11081
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 11081; omega)
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 11083; omega)
            · 
              by_cases h37 : i < 11084
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 11084; omega)
              · 
                by_cases h38 : i < 11085
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 11085; omega)
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 11086; omega)
          · 
            by_cases h39 : i < 11089
            · 
              by_cases h40 : i < 11087
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 11087; omega)
              · 
                by_cases h41 : i < 11088
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 11088; omega)
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 11089; omega)
            · 
              by_cases h42 : i < 11091
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 11091; omega)
              · 
                by_cases h43 : i < 11092
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 11092; omega)
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 11094; omega)
    · 
      by_cases h44 : i < 11137
      · 
        by_cases h45 : i < 11117
        · 
          by_cases h46 : i < 11106
          · 
            by_cases h47 : i < 11097
            · 
              by_cases h48 : i < 11095
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 11095; omega)
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 11097; omega)
            · 
              by_cases h49 : i < 11100
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 11100; omega)
              · 
                by_cases h50 : i < 11103
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 11103; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 11106; omega)
          · 
            by_cases h51 : i < 11110
            · 
              by_cases h52 : i < 11108
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 11108; omega)
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 11110; omega)
            · 
              by_cases h53 : i < 11113
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 11113; omega)
              · 
                by_cases h54 : i < 11115
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 11115; omega)
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 11117; omega)
        · 
          by_cases h55 : i < 11127
          · 
            by_cases h56 : i < 11121
            · 
              by_cases h57 : i < 11119
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 11119; omega)
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 11121; omega)
            · 
              by_cases h58 : i < 11123
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 11123; omega)
              · 
                by_cases h59 : i < 11125
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 11125; omega)
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 11127; omega)
          · 
            by_cases h60 : i < 11133
            · 
              by_cases h61 : i < 11129
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 11129; omega)
              · 
                by_cases h62 : i < 11131
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 11131; omega)
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 11133; omega)
            · 
              by_cases h63 : i < 11135
              · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 11135; omega)
              · 
                by_cases h64 : i < 11136
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 11136; omega)
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 11137; omega)
      · 
        by_cases h65 : i < 11148
        · 
          by_cases h66 : i < 11142
          · 
            by_cases h67 : i < 11139
            · 
              by_cases h68 : i < 11138
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 11138; omega)
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 11139; omega)
            · 
              by_cases h69 : i < 11140
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 11140; omega)
              · 
                by_cases h70 : i < 11141
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 11141; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 11142; omega)
          · 
            by_cases h71 : i < 11145
            · 
              by_cases h72 : i < 11143
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 11143; omega)
              · 
                by_cases h73 : i < 11144
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 11144; omega)
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 11145; omega)
            · 
              by_cases h74 : i < 11146
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 11146; omega)
              · 
                by_cases h75 : i < 11147
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 11147; omega)
                · exact (by omega : 11147 = i) ▸ st_11147_ok
        · 
          by_cases h76 : i < 11161
          · 
            by_cases h77 : i < 11153
            · 
              by_cases h78 : i < 11150
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 11150; omega)
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 11153; omega)
            · 
              by_cases h79 : i < 11156
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 11156; omega)
              · 
                by_cases h80 : i < 11158
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 11158; omega)
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 11161; omega)
          · 
            by_cases h81 : i < 11172
            · 
              by_cases h82 : i < 11164
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 11164; omega)
              · 
                by_cases h83 : i < 11168
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 11168; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 11172; omega)
            · 
              by_cases h84 : i < 11175
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 11175; omega)
              · 
                by_cases h85 : i < 11178
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 11178; omega)
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 11181; omega)
  · 
    by_cases h86 : i < 11329
    · 
      by_cases h87 : i < 11221
      · 
        by_cases h88 : i < 11205
        · 
          by_cases h89 : i < 11189
          · 
            by_cases h90 : i < 11183
            · 
              by_cases h91 : i < 11182
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 11182; omega)
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 11183; omega)
            · 
              by_cases h92 : i < 11185
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 11185; omega)
              · 
                by_cases h93 : i < 11187
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 11187; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 11189; omega)
          · 
            by_cases h94 : i < 11194
            · 
              by_cases h95 : i < 11191
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 11191; omega)
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 11194; omega)
            · 
              by_cases h96 : i < 11197
              · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 11197; omega)
              · 
                by_cases h97 : i < 11201
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 11201; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 11205; omega)
        · 
          by_cases h98 : i < 11213
          · 
            by_cases h99 : i < 11208
            · 
              by_cases h100 : i < 11207
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 11207; omega)
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 11208; omega)
            · 
              by_cases h101 : i < 11210
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 11210; omega)
              · 
                by_cases h102 : i < 11212
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 11212; omega)
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 11213; omega)
          · 
            by_cases h103 : i < 11216
            · 
              by_cases h104 : i < 11214
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 11214; omega)
              · 
                by_cases h105 : i < 11215
                · exact (by omega : 11214 = i) ▸ st_11214_ok
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 11216; omega)
            · 
              by_cases h106 : i < 11217
              · exact (by omega : 11216 = i) ▸ st_11216_ok
              · 
                by_cases h107 : i < 11219
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 11219; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 11221; omega)
      · 
        by_cases h108 : i < 11270
        · 
          by_cases h109 : i < 11239
          · 
            by_cases h110 : i < 11228
            · 
              by_cases h111 : i < 11224
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 11224; omega)
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 11228; omega)
            · 
              by_cases h112 : i < 11231
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 11231; omega)
              · 
                by_cases h113 : i < 11234
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 11234; omega)
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 11239; omega)
          · 
            by_cases h114 : i < 11254
            · 
              by_cases h115 : i < 11244
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 11244; omega)
              · 
                by_cases h116 : i < 11249
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 11249; omega)
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 11254; omega)
            · 
              by_cases h117 : i < 11259
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 11259; omega)
              · 
                by_cases h118 : i < 11264
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 11264; omega)
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 11270; omega)
        · 
          by_cases h119 : i < 11296
          · 
            by_cases h120 : i < 11280
            · 
              by_cases h121 : i < 11275
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 11275; omega)
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 11280; omega)
            · 
              by_cases h122 : i < 11285
              · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 11285; omega)
              · 
                by_cases h123 : i < 11290
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 11290; omega)
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 11296; omega)
          · 
            by_cases h124 : i < 11313
            · 
              by_cases h125 : i < 11302
              · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 11302; omega)
              · 
                by_cases h126 : i < 11307
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 11307; omega)
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 11313; omega)
            · 
              by_cases h127 : i < 11319
              · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 11319; omega)
              · 
                by_cases h128 : i < 11324
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 11324; omega)
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 11329; omega)
    · 
      by_cases h129 : i < 11402
      · 
        by_cases h130 : i < 11353
        · 
          by_cases h131 : i < 11347
          · 
            by_cases h132 : i < 11340
            · 
              by_cases h133 : i < 11334
              · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 11334; omega)
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 11340; omega)
            · 
              by_cases h134 : i < 11343
              · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 11343; omega)
              · 
                by_cases h135 : i < 11346
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 11346; omega)
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 11347; omega)
          · 
            by_cases h136 : i < 11350
            · 
              by_cases h137 : i < 11348
              · exact (by omega : 11347 = i) ▸ st_11347_ok
              · 
                by_cases h138 : i < 11349
                · exact (by omega : 11348 = i) ▸ st_11348_ok
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 11350; omega)
            · 
              by_cases h139 : i < 11351
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 11351; omega)
              · 
                by_cases h140 : i < 11352
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 11352; omega)
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 11353; omega)
        · 
          by_cases h141 : i < 11369
          · 
            by_cases h142 : i < 11356
            · 
              by_cases h143 : i < 11354
              · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 11354; omega)
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 11356; omega)
            · 
              by_cases h144 : i < 11359
              · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 11359; omega)
              · 
                by_cases h145 : i < 11364
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 11364; omega)
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 11369; omega)
          · 
            by_cases h146 : i < 11386
            · 
              by_cases h147 : i < 11374
              · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 11374; omega)
              · 
                by_cases h148 : i < 11380
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 11380; omega)
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 11386; omega)
            · 
              by_cases h149 : i < 11391
              · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 11391; omega)
              · 
                by_cases h150 : i < 11396
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 11396; omega)
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 11402; omega)
      · 
        by_cases h151 : i < 11456
        · 
          by_cases h152 : i < 11429
          · 
            by_cases h153 : i < 11413
            · 
              by_cases h154 : i < 11407
              · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 11407; omega)
              · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 11413; omega)
            · 
              by_cases h155 : i < 11419
              · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 11419; omega)
              · 
                by_cases h156 : i < 11425
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 11425; omega)
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 11429; omega)
          · 
            by_cases h157 : i < 11445
            · 
              by_cases h158 : i < 11434
              · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 11434; omega)
              · 
                by_cases h159 : i < 11440
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 11440; omega)
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 11445; omega)
            · 
              by_cases h160 : i < 11449
              · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 11449; omega)
              · 
                by_cases h161 : i < 11452
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 11452; omega)
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 11456; omega)
        · 
          by_cases h162 : i < 11481
          · 
            by_cases h163 : i < 11466
            · 
              by_cases h164 : i < 11461
              · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 11461; omega)
              · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 11466; omega)
            · 
              by_cases h165 : i < 11471
              · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 11471; omega)
              · 
                by_cases h166 : i < 11477
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 11477; omega)
                · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 11481; omega)
          · 
            by_cases h167 : i < 11489
            · 
              by_cases h168 : i < 11484
              · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 11484; omega)
              · 
                by_cases h169 : i < 11487
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 11487; omega)
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 11489; omega)
            · 
              by_cases h170 : i < 11493
              · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 11493; omega)
              · 
                by_cases h171 : i < 11497
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 11497; omega)
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 11500; omega)

end NarP22

end XYXAvoid
