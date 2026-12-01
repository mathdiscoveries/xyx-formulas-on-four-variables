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
# Shared Narayana Library Verification Part 49 (states 20743..21144)
-/

@[expose] public section

namespace XYXAvoid

section NarP49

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
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20697 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9089 1 0 2 0 [8,3,4,0,2,1,9,6,7])) (DG 7 0)) (DG 1 0)) (DG 5 0)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 5) (DF 4) (DF 0) (SB (SW 2349 2 0 3 0 [4,3,0,2,9])) (DF 0) (DF 4) (DF 4)) (DF 1) (SB (SW 9999 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20698 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11154 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DG 7 0)) (DG 1 0)) (DG 5 0)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 5) (DF 4) (DF 0) (SB (SW 745 0 3 0 0 [3,0,2,8])) (DF 0) (DF 4) (DF 4)) (DF 1) (SB (SW 9998 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 20743 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20699 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10896 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 6 0)) (DG 1 0)) (DR 8)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 8) (DF 4) (DF 0) (SB (SW 745 0 3 0 0 [3,0,2,7])) (DF 0) (DF 4) (DF 4)) (DF 1) (SB (SW 10003 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20700 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 6 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8450 1 0 2 0 [8,3,0,2,1,9,6,5,7])) (DG 7 0)) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 0) (SB (SW 2508 0 2 3 0 [3,0,1,2,7])) (DF 0) (DF 4) (DF 4)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 10012 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 20745 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20701 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 9 1) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11153 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DR 9)) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 0) (SB (SW 2475 3 0 2 0 [4,7,9,0,1])) (DF 0) (DF 3) (DF 3)) (DF 1) (SB (SW 10035 1 2 3 0 [0,3,4,1,6,5,2,8,9,7])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20702 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8997 0 1 2 0 [8,2,0,1,9,4,3,5,7])) (DG 7 0)) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 0) (SB (SW 2344 2 3 0 0 [3,7,4,8,0])) (DF 0) (DF 3) (DF 3)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 10034 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 20747 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21871 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 5725 0 1 3 0 [5,1,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 9986 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (SB (SW 341 1 3 0 0 [0,4,7])) (DF 1) (DF 1) (DF 0)) (SB (SW 4257 1 0 2 0 [8,4,2,7,0,1,9])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1093 0 2 0 0 [7,1,9,5,6]))) (SB (SW 728 2 0 0 0 [3,5,2,0])) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (SB (SW 8209 0 2 3 0 [2,0,1,3,5,6,4,7,8]))),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21872 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 2687 1 3 2 0 [0,2,4,7,9,1])) (DF 0) (DF 0) (SB (SW 213 2 3 0 0 [1,6])) (DF 1) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (DF 4))
]
private theorem sl3_ok : checkNarSlice certNarTbl 20749 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21873 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 10733 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 9993 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (SB (SW 348 2 3 0 0 [1,6,7])) (DF 1) (DF 1) (DF 0)) (SB (SW 1093 0 2 0 0 [7,1,9,5,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 728 2 0 0 0 [3,5,2,0])) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (SB (SW 8210 0 2 3 0 [2,0,1,3,5,6,4,7,8])))
]
private theorem sl4_ok : checkNarSlice certNarTbl 20751 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20373 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 20382 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 5726 0 1 3 0 [5,1,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 9917 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (SB (SW 9944 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (SB (SW 721 2 0 0 0 [9,7,7,1])) (DF 4) (DF 7) (DF 4) (DF 7)) (DF 3) (DF 4) (DF 3) (DF 0) (SB (SW 2343 2 0 3 0 [3,5,2,0,4])) (DF 0) (DF 3) (DF 3))
]
private theorem sl5_ok : checkNarSlice certNarTbl 20752 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 11621 0 1 2 3 [0,1,3,7,8,9]))) (BP 3 (DG 4 1) (DN (SW 20707 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 13681 0 1 2 3 [0,1,3,4,5,6,7,8,9]))))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 740 0 3 0 0 [5,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (SB (SW 721 2 0 0 0 [9,7,7,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4)) (DF 3) (DF 4) (DF 3) (DF 0) (DF 8) (DF 0) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20709 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6102 0 1 2 0 [7,0,1,8,3,9,5,6])) (DG 6 0)) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 10000 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 0) (SB (SW 2344 2 3 0 0 [3,6,4,7,0])) (DF 0) (DF 3) (DF 3))
]
private theorem sl6_ok : checkNarSlice certNarTbl 20753 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20388 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0)) (BS 3 (BP 3 (DG 3 1) (DN (SW 20391 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0))) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 5) (DF 3) (DF 5) (DF 0) (SB (SW 4383 0 2 3 0 [2,0,1,5,6,7,8])) (DF 0) (DF 3) (DF 5)) (DF 1) (SB (SW 9930 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (SB (SW 9952 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (SB (SW 721 2 0 0 0 [9,7,7,1])) (DF 3) (DF 7) (DF 3) (DF 7)) (SB (SW 6460 1 3 0 0 [5,3,2,6,8,9,7,4,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl7_ok : checkNarSlice certNarTbl 20755 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (BP 3 (DG 3 1) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 11627 2 1 0 3 [5,4,6,2,3,7]))) (BP 3 (DG 3 1) (DN (SW 20711 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 13682 0 1 2 3 [0,1,3,4,5,6,7,8,9]))))) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 5) (DF 3) (DF 5) (DF 0) (DF 8) (DF 0) (DF 3) (DF 5)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (SB (SW 721 2 0 0 0 [9,7,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (SB (SW 740 0 3 0 0 [4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl8_ok : checkNarSlice certNarTbl 20756 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 1 0)) (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DG 3 1) (DN (SW 21874 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 3144 3 0 2 0 [3,2,0,1,6,5])) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (SB (SW 10734 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (DF 1) (SB (SW 9991 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (SB (SW 341 1 3 0 0 [0,3,7])) (DF 1) (DF 1) (DF 0)) (SB (SW 4257 1 0 2 0 [8,3,2,7,0,1,9])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1093 0 2 0 0 [7,1,9,4,6]))) (SB (SW 10732 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 1 0)) (BS 2 (BP 2 (DG 5 0) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21875 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 8) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (DF 3)) (DF 1) (SB (SW 2687 1 3 2 0 [0,2,3,7,9,1])) (DF 0) (DF 0) (SB (SW 213 2 3 0 0 [1,6])) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl9_ok : checkNarSlice certNarTbl 20757 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 1 0)) (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DG 3 1) (DN (SW 21876 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 728 3 0 0 0 [3,7,2,0])) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (SB (SW 10735 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (DF 1) (SB (SW 9995 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (SB (SW 348 2 3 0 0 [1,6,7])) (DF 1) (DF 1) (DF 0)) (SB (SW 1093 0 2 0 0 [7,1,9,4,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 8199 0 1 3 0 [4,1,0,5,2,3,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20716 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 3 (DG 6 0) (DG 3 0))) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8448 1 0 2 0 [8,2,7,0,1,9,5,4,6])) (DG 6 0)) (DG 1 0)) (DG 3 0)) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 2475 3 0 2 0 [3,7,9,0,1])) (DF 0) (DF 3) (DF 3)) (DF 1) (SB (SW 10015 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl10_ok : checkNarSlice certNarTbl 20759 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20382 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 3617 1 3 2 0 [0,2,4,3,7,1,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (SB (SW 3623 1 0 2 0 [8,4,2,3,7,1,6])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 7) (DF 4) (DF 6)) (DF 3) (DF 4) (DF 3) (DF 0) (SB (SW 2431 2 0 3 0 [3,5,2,0,4])) (DF 0) (DF 3) (DF 3)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20391 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 5) (DF 3) (DF 5) (DF 0) (SB (SW 744 0 2 0 0 [2,0,1,5])) (DF 0) (DF 3) (DF 5)) (DF 1) (SB (SW 3660 1 3 2 0 [0,3,7,9,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (SB (SW 4831 1 0 2 0 [8,3,2,7,1,9,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 20761 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20717 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 6133 1 0 2 0 [8,3,4,2,1,9,6,7]))) (DG 1 0)) (DG 5 0)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 8999 0 1 3 0 [6,1,0,2,3,4,7,8,9]))) (DG 2 0)) (DG 4 0)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 0) (SB (SW 745 0 2 0 0 [3,0,1,6])) (DF 0) (DF 4) (DF 4)) (DF 1) (SB (SW 10008 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 20763 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20718 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 8451 1 0 3 0 [5,3,0,1,2,6,8,7,9]))) (DG 2 0)) (DG 4 0)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 8447 1 0 2 0 [8,3,7,0,2,1,9,5,6]))) (DG 1 0)) (DR 8)) (DG 0 0)) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 0) (SB (SW 745 0 3 0 0 [3,0,2,7])) (DF 0) (DF 4) (DF 4)) (DF 1) (SB (SW 10011 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 20764 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20719 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 8998 0 1 3 0 [5,1,0,2,6,3,4,7,9]))) (DG 2 0)) (DG 3 0)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 11155 0 1 2 0 [7,2,0,1,8,4,3,9,5,6]))) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 2474 3 0 2 0 [4,7,9,0,5])) (DF 0) (DF 3) (DF 3)) (DF 1) (SB (SW 10036 1 3 2 0 [0,4,3,2,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 20765 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20376 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 11065 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DG 4 0)) (DG 3 0)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 9921 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (SB (SW 9945 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 745 0 2 0 0 [2,0,1,5])) (DF 0) (DF 3) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 20720 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 4 1) (DN (SW 10980 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])))) (DG 3 0)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 8) (DF 0) (DF 3) (DF 3))
]
private theorem sl15_ok : checkNarSlice certNarTbl 20766 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20721 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11158 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DR 6)) (DG 4 0)) (DG 3 0)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 10001 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 6) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 745 0 2 0 0 [2,0,1,5])) (DF 0) (DF 3) (DF 3))
]
private theorem sl16_ok : checkNarSlice certNarTbl 20768 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20722 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 11159 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0)) (DG 3 0)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 6103 0 1 2 0 [7,0,1,8,3,9,5,6]))) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DR 7)))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 10009 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 745 0 2 0 0 [2,0,1,5])) (DF 0) (DF 3) (DF 3))
]
private theorem sl17_ok : checkNarSlice certNarTbl 20769 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20389 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0))) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 11062 3 1 0 0 [6,9,8,7,5,3,2,4,0,1]))) (DG 3 0)) (DR 5)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 3) (DF 5) (DF 0) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 3) (DF 5)) (DF 1) (SB (SW 9931 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (SB (SW 9953 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 7)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 20723 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DN (SW 10979 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])))) (DR 5)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 3) (DF 5) (DF 0) (DF 8) (DF 0) (DF 3) (DF 5)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3))
]
private theorem sl18_ok : checkNarSlice certNarTbl 20770 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20724 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0))) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 9000 0 1 3 0 [4,1,0,5,2,3,6,7,9])) (DR 6)) (DG 3 0)) (DR 5)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 0) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 3) (DF 3)) (DF 1) (SB (SW 10006 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3) (DF 3) (DF 3))
]
private theorem sl19_ok : checkNarSlice certNarTbl 20772 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20725 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 8449 1 0 2 0 [8,2,7,0,1,9,5,4,6]))) (DG 1 0)) (DG 3 0)) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 9001 0 1 3 0 [4,1,0,5,2,3,6,7,9]))) (DG 3 0)) (DR 5)) (DG 0 0)) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 3) (DF 3)) (DF 1) (SB (SW 10014 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 20773 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20379 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (SB (SW 574 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [7,1])) (DG 1 1)) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DR 7)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 6) (DF 4) (DF 6)) (DF 1) (SB (SW 574 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 0) (SB (SW 723 3 2 0 0 [4,8,9,3])) (DF 0) (DF 3) (DF 3))
]
private theorem sl21_ok : checkNarSlice certNarTbl 20774 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 2038 3 0 2 0 [7,9,1]))) (BP 3 (DG 4 1) (DN (SW 20730 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [7,1])) (DG 1 1)) (DG 1 0)) (DG 4 0)) (DG 0 0)) (DR 7)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 8) (DF 0) (DF 3) (DF 3))
]
private theorem sl22_ok : checkNarSlice certNarTbl 20775 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20390 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 4832 1 0 2 0 [8,3,2,7,1,9,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [7,1])) (DG 1 1)) (DG 1 0)) (DG 3 0)) (DG 0 0)) (DR 7))))) (DF 3) (DF 6) (DF 3) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 6))) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 3) (DF 5) (DF 0) (SB (SW 724 3 2 0 0 [3,8,9,5])) (DF 0) (DF 3) (DF 5)) (DF 1) (SB (SW 2703 1 3 2 0 [0,3,7,9,5,4])) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 20776 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (BP 3 (DG 3 1) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 2038 3 0 2 0 [7,9,1]))) (BP 3 (DG 3 1) (DN (SW 20731 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (BS 2 (DG 5 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 214 0 2 0 0 [7,1])) (DG 1 1)) (DG 1 0)) (DG 3 0)) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 3) (DF 5) (DF 0) (DF 8) (DF 0) (DF 3) (DF 5)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 7) (DF 1) (DF 1) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 20777 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21831 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 24015 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (BP 3 (DN (SW 23472 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23474 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)) (BP 3 (DN (SW 22152 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23475 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1)) (BP 3 (DN (SW 22164 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22166 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)) (BP 3 (DN (SW 22008 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (SB (SW 11081 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 11093 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11090 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0)) (DF 0) (SB (SW 10324 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (SB (SW 1862 1 3 0 0 [0,0,3,5,2,2,8])) (SB (SW 1054 1 2 0 0 [0,3,4,1,6])) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 20778 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20865 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 23430 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (BP 3 (DG 2 1) (DN (SW 22331 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (SB (SW 10328 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 10325 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 992 1 3 0 0 [0,3,2,2,8])) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 20779 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20864 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 23459 3 2 0 1 [9,8,7,6,2,1,0,5,4,3]))) (BP 3 (DG 2 1) (DN (SW 22438 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (SB (SW 10335 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 589 3 1 0 0 [2,8,0,5])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 3062 1 2 3 0 [0,3,4,5,1,2])) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 20780 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20863 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 23423 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (BP 3 (DG 2 1) (DN (SW 22503 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (SB (SW 10332 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 589 3 2 0 0 [2,7,1,6])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 992 1 3 0 0 [0,3,2,2,8])) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 20781 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21431 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23889 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1)) (BP 3 (DN (SW 23091 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 714 1 2 0 0 [8,5,4,9])) (DF 2) (DF 2) (SB (SW 1054 1 2 0 0 [8,5,4,9,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 10047 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 1054 1 2 0 0 [0,3,4,1,6])) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 20782 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21430 0 3 2 1 [2,1,0,8,9,7,6,3,5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23896 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DG 2 1)) (BP 3 (DN (SW 23093 1 3 2 0 [5,4,3,9,8,6,7,0,2,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 5121 2 1 0 0 [9,7,6,4,5,3,8,2])) (DF 2) (DF 2) (SB (SW 4167 2 1 0 0 [9,7,6,5,3,8,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 607 3 1 0 0 [2,8,0,5])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 4164 1 2 3 0 [0,3,4,5,1,6,2])) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 20783 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21429 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23886 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (BP 3 (DN (SW 23094 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 2) (SB (SW 714 2 1 0 0 [9,6,5,8])) (DF 2) (DF 2) (SB (SW 10383 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 607 3 2 0 0 [2,7,1,6])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 1367 1 3 0 0 [0,0,3,2,8,7])) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 20784 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21832 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21839 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21849 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 24018 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 23478 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 23496 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 22178 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])))) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 10328 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 1054 1 2 0 0 [8,5,4,9,7])) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 11160 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11130 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0)) (DF 0) (SB (SW 10327 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 1054 1 2 0 0 [0,3,4,1,6])) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 20785 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21833 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21840 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21866 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DN (SW 24017 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 23477 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 23479 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 22177 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])))) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 10335 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 4167 2 1 0 0 [9,7,6,5,3,8,2])) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 11098 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11105 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0)) (DF 0) (SB (SW 10326 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 10382 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 20786 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21834 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21841 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21841 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 24019 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DN (SW 23480 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DN (SW 23480 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DN (SW 22180 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 11107 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11107 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0)) (DF 2) (SB (SW 10332 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 10383 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2)) (DF 0) (SB (SW 10332 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 10383 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 20787 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21839 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24018 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23478 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23496 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22178 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10687 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10692 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 11012 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11009 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0)) (DF 0) (SB (SW 7791 1 2 3 0 [0,3,4,5,1,6,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 1054 1 2 0 0 [0,3,4,1,6])) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 20788 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21840 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24017 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23477 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23479 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22177 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10697 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10698 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 11025 3 0 1 0 [7,9,8,2,1,0,6,5,3,4])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11057 3 2 0 0 [5,9,8,4,7,6,3,2,1,0])) (DF 0)) (DF 0) (SB (SW 10329 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 471 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 20789 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21841 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24019 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23480 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23480 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22180 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10694 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10695 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8116 0 1 2 0 [7,2,0,8,3,4,9,5,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1))))))) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 10998 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11109 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0)) (DF 0) (SB (SW 10333 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 711 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 20790 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21879 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23539 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 10330 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 1054 1 2 0 0 [0,3,4,1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21850 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23565 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 5522 1 2 3 0 [0,3,4,5,1,6,2,9])) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 20791 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21880 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23535 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 5524 1 2 3 0 [0,3,4,1,6,2,8,9])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21881 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23905 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 1054 1 2 0 0 [8,5,4,9,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 10331 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 1054 1 2 0 0 [0,3,4,1,6])) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 20793 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21882 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23910 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 4167 2 1 0 0 [9,7,6,5,3,8,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 472 1 3 0 0 [3,5,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21835 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23903 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 2) (SB (SW 10383 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 2) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 20795 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20111 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23472 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DN (SW 22471 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 22164 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 22008 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 1090 1 3 0 0 [0,3,5,2,8]))) (DL 2)) (DR 1))) (DR 0))))) (DF 2) (DF 0)) (DF 2) (DF 2) (SB (SW 714 1 2 0 0 [8,5,4,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11081 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 11161 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 8798 2 0 3 0 [4,6,7,3,0,2,5,9,8])) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 20797 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20042 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DN (SW 23474 1 3 2 0 [5,4,3,9,8,6,7,0,2,1]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DN (SW 22152 2 3 1 0 [7,6,9,8,4,5,3,1,2,0]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 22166 1 3 2 0 [5,4,3,9,8,6,7,0,2,1]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 22008 1 2 3 0 [4,5,3,6,7,9,8,0,1,2]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 5121 2 1 0 0 [9,7,6,4,5,3,8,2])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11093 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 8981 1 0 3 0 [6,4,3,5,1,2,7,8,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11116 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,6])) (DF 2) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 20798 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20075 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 23475 2 3 1 0 [6,5,9,8,7,4,3,1,2,0]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 22164 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DN (SW 22480 3 1 2 0 [8,9,7,4,3,6,5,2,0,1]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 22008 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 8762 1 0 3 0 [5,4,3,1,2,6,8,7,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 8986 2 3 0 0 [4,5,6,8,7,3,1,2,0])) (DF 0)) (DF 2) (DF 2) (SB (SW 714 2 1 0 0 [9,6,5,8])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11090 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,5])) (DF 2) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 20799 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23472 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22152 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22164 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22008 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11081 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 9002 0 1 3 0 [6,1,0,2,3,4,7,8,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 8799 2 0 3 0 [4,6,7,3,0,2,5,9,8])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (SB (SW 1539 1 3 0 0 [0,0,3,5,2,8])) (DF 2) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 20800 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23474 1 3 2 0 [5,4,3,9,8,6,7,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22152 2 3 1 0 [7,6,9,8,4,5,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22166 1 3 2 0 [5,4,3,9,8,6,7,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22008 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11093 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 8983 1 0 3 0 [6,4,3,5,1,2,7,8,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11122 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,6])) (DF 2) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 20801 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23475 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22164 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22166 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22008 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (SB (SW 8763 1 0 3 0 [5,4,3,1,2,6,8,7,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 8987 2 3 0 0 [4,5,6,8,7,3,1,2,0])) (DF 0)) (DF 2) (DF 2) (SB (SW 11090 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,5])) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22331 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 20802 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22438 3 2 0 1 [9,8,7,6,2,1,0,5,4,3]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22503 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 20804 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23091 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 344 1 2 0 0 [8,4,9])) (DG 1 1)) (DL 9)) (DG 0 1)) (DL 8)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23093 1 3 2 0 [5,4,3,9,8,6,7,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2552 1 2 0 0 [5,4,3,7,2])) (DG 1 1)) (DL 9)) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 20806 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23094 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 344 1 2 0 0 [8,4,9])) (DG 1 1)) (DL 9)) (DG 0 1)) (DL 8)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21884 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23884 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (BP 3 (DN (SW 23090 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (SB (SW 2418 1 2 3 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 7) (SB (SW 1054 1 2 0 0 [0,2,3,1,5])) (DF 0)) (DF 4) (SB (SW 714 1 2 0 0 [8,4,3,9])) (DF 4) (DF 4) (SB (SW 1054 1 2 0 0 [8,4,3,9,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 20808 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20073 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DN (SW 23471 1 3 2 0 [4,3,2,8,9,7,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22163 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 1091 1 2 0 0 [0,2,3,1,5]))) (DG 4 0)) (DR 1))) (DR 0))))) (DF 7) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 11163 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1)) (DF 7) (DF 4) (SB (SW 714 1 2 0 0 [8,4,3,9])) (DF 4) (DF 7) (DF 4) (DF 4) (SB (SW 11080 1 2 0 0 [8,4,3,2,9,6,5,7,0,1]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 8995 2 0 3 0 [3,5,6,2,1,0,4,7,8])) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 20810 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21848 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 24014 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (BP 3 (DN (SW 23471 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23473 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (BP 3 (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23470 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1)) (BP 3 (DN (SW 22163 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22165 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 7 0)) (BP 3 (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 7 0))) (DG 1 1))) (DG 0 1)))))) (DF 0) (SB (SW 7782 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DN (SW 1091 1 2 0 0 [0,2,3,1,5])) (DG 7 0))) (DR 1))) (DR 0))))) (SB (SW 1054 1 2 0 0 [0,2,3,1,5])) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 11082 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 7) (DF 4) (SB (SW 11080 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11079 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 20811 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21883 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 23421 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (BP 3 (DG 4 1) (DN (SW 22302 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (SB (SW 2417 1 2 3 0 [0,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 7) (SB (SW 1054 1 2 0 0 [0,2,3,1,5])) (DF 0)) (SB (SW 10327 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 20812 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21849 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 24018 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23478 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23496 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22178 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 7 0))) (DG 1 1))) (DG 0 1)))))) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10686 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10691 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 10999 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1)) (DF 0) (SB (SW 6228 1 2 3 0 [2,3,4,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 7) (SB (SW 471 1 3 0 0 [2,4,7])) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 10996 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 20813 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21885 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23536 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 7) (SB (SW 1054 1 2 0 0 [0,2,3,1,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21886 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23901 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 7) (SB (SW 472 1 3 0 0 [2,4,7])) (DF 0)) (DF 4) (SB (SW 1054 1 2 0 0 [8,4,3,9,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 20814 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23471 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22163 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 7 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 1091 1 2 0 0 [0,2,3,1,5])) (DG 7 0)) (DG 4 0)) (DR 1))) (DR 0))))) (DF 7) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (SB (SW 11164 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1)) (DF 4) (DF 4) (SB (SW 11080 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 8996 2 0 3 0 [3,5,6,2,1,0,4,7,8])) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22302 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0)) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 20816 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23090 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 344 1 2 0 0 [8,3,9])) (DG 1 1)) (DL 9)) (DG 0 1)) (DL 8)))))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20784 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22393 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 7 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 7 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (SB (SW 589 2 1 0 0 [9,7,8,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 4274 3 1 0 0 [7,9,8,4,3,6,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1074 3 2 0 0 [5,8,9,4,7])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 589 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 3 0 0 [0,3,2,2,8])) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 20818 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20783 0 3 2 1 [2,1,0,7,9,8,6,5,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22387 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (SB (SW 4158 1 0 3 0 [5,3,1,2,6,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 10591 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (SB (SW 589 2 1 0 0 [9,6,8,4])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 3053 1 3 2 0 [0,2,8,7,9,1])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,5])) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 20820 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20782 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22390 2 3 1 0 [7,6,5,9,8,3,4,1,2,0]))) (DG 7 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 7 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (SB (SW 5513 1 2 0 0 [9,3,6,7,5,8,0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 5592 2 3 0 0 [3,6,7,4,9,8,2,0])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (SB (SW 10342 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10404 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 20821 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20824 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23011 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1)) (DG 7 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 7 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 5526 1 2 0 0 [8,5,4,3,9,6,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 4955 3 1 0 0 [7,9,8,4,3,6,2,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 589 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4168 1 2 3 0 [0,3,4,5,1,7,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20827 0 2 3 1 [1,2,0,7,6,8,9,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22985 2 3 1 0 [7,6,9,8,4,5,3,1,2,0])) (DG 2 1)) (DG 7 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 7 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 4300 2 1 0 0 [9,6,5,3,8,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 607 3 1 0 0 [7,9,6,5])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 607 3 1 0 0 [2,8,0,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 20822 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20826 0 2 3 1 [1,2,0,6,5,7,9,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22981 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 2 1)) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (SB (SW 597 3 1 0 0 [6,9,8,5])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 10406 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 597 3 1 0 0 [2,7,8,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20823 0 2 3 1 [1,2,0,5,7,6,9,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22974 2 3 1 0 [7,6,5,9,8,4,3,1,2,0])) (DG 2 1)) (DG 7 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 7 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 6 0)) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 992 1 2 0 0 [8,4,9,9,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (SB (SW 607 3 1 0 0 [7,9,6,4])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4272 2 1 3 0 [1,5,6,7,3,4,9])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 20824 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20822 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22977 2 3 1 0 [7,6,5,9,8,3,4,1,2,0])) (DG 2 1)) (DG 7 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 7 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 10386 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (SB (SW 10049 3 1 0 0 [7,9,8,6,4,3,5,2,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 2 3 0 0 [1,5,7,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1002 2 3 0 0 [1,1,7,2,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20825 0 2 3 1 [1,2,0,5,6,7,9,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23458 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1)) (DG 9 1))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (DG 9 1)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (SB (SW 4157 1 3 0 0 [6,4,9,7,5,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 2) (DF 9) (DF 2) (DF 2) (SB (SW 992 1 2 0 0 [8,4,9,9,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 607 3 1 0 0 [2,7,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7907 1 2 3 0 [0,3,4,1,5,2,8,9,7])) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 20826 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20867 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DN (SW 20886 0 2 1 3 [1,0,2,6,7,3,4,5,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 20900 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 23635 2 0 3 1 [6,7,1,2,0,9,8,4,3,5]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 22564 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (SB (SW 589 2 1 0 0 [9,7,8,4])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 5526 1 2 0 0 [8,5,4,3,9,6,1,2])) (DF 2)) (SB (SW 10751 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1091 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 589 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4170 1 2 3 0 [0,3,4,5,1,7,2])) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 20828 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20868 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])) (DN (SW 20887 0 2 1 3 [1,0,2,6,7,3,4,5,8,9]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 21031 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DN (SW 23457 2 1 3 0 [6,7,4,5,3,9,8,1,0,2]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 22431 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (SB (SW 4274 2 1 0 0 [9,7,6,5,3,8,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 4300 2 1 0 0 [9,6,5,3,8,0,2])) (DF 2)) (SB (SW 10345 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1090 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 10339 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 20829 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20870 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 20888 0 2 1 3 [1,0,2,5,6,3,4,7,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 20885 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 23461 2 1 3 0 [5,6,4,3,9,8,7,1,0,2]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DN (SW 22556 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (SB (SW 10352 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 5593 2 3 0 0 [4,5,6,8,7,3,1,2])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 589 2 1 0 0 [9,6,8,4])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 10406 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DF 2)) (DF 0) (SB (SW 10342 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,5])) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 20830 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20866 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])) (DN (SW 20883 0 2 1 3 [1,0,2,5,6,7,3,4,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 20894 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 23453 2 1 0 3 [6,5,7,3,4,1,0,2,9,8]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 22397 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 6 0)) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))))) (DF 2) (SB (SW 4158 1 0 2 0 [8,3,2,1,9,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 992 1 2 0 0 [8,4,9,9,6])) (DF 2)) (DF 0) (DF 0) (SB (SW 1091 0 3 0 0 [3,0,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)) (SB (SW 10364 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 5517 1 3 2 0 [0,4,2,8,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 20831 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20869 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DN (SW 20884 0 2 1 3 [1,0,2,5,6,7,3,4,8,9]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 21951 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])) (DN (SW 23452 2 1 3 0 [6,7,5,3,4,9,8,1,0,2]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 16168 2 1 3 0 [6,7,5,3,4,9,8,1,2])))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 2) (SB (SW 5513 1 2 0 0 [9,3,6,7,5,8,0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 10386 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2)) (DF 0) (DF 0) (SB (SW 7998 2 3 0 0 [3,6,7,4,9,8,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (SB (SW 10350 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10405 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 20832 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20886 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23635 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22564 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1367 2 1 0 0 [9,9,7,8,4,5]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 472 2 0 0 0 [7,6,2]))) (BP 2 (DG 1 1) (DN (SW 2494 1 2 0 0 [8,9,6,0,2])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (SB (SW 10752 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 589 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 3068 1 2 3 0 [0,3,4,5,1,7])) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 20833 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20887 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23457 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22431 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10388 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 712 2 0 0 0 [9,8,1,2]))) (BP 2 (DG 1 1) (DN (SW 5955 2 1 0 0 [9,6,4,5,3,8,1,2])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (SB (SW 10348 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 10340 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 20834 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20888 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23461 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22556 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7891 2 1 0 0 [9,6,5,8,4,3,7,1,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 712 2 0 0 0 [9,7,1,2]))) (BP 2 (DG 1 1) (DN (SW 3180 1 0 2 0 [8,3,7,2,1,9])))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1))))))) (DF 2)) (SB (SW 10353 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 7800 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 373 2 3 0 0 [1,6,7])) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 20835 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20883 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23453 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22397 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 6 0)) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10387 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 472 2 0 0 0 [7,5,2]))) (BP 2 (DG 1 1) (DN (SW 845 2 1 0 0 [9,9,6,8,4])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)) (SB (SW 7859 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 954 2 3 0 0 [1,1,5,7,9])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 20836 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20884 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23452 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16168 2 1 3 0 [6,7,5,3,4,9,8,1,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 4342 1 2 0 0 [9,4,3,7,5,8,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 472 2 0 0 0 [7,5,2]))) (BP 2 (DG 1 1) (DN (SW 774 0 2 0 0 [8,2,1,5])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (SB (SW 7808 1 3 0 0 [6,3,4,7,9,8,5,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 373 2 3 0 0 [1,7,8])) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 20837 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20885 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23461 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22556 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 5542 2 1 0 0 [9,6,5,8,3,4,7,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 712 2 0 0 0 [9,7,1,2]))) (BP 2 (DG 1 1) (DN (SW 774 0 2 0 0 [7,2,1,5])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (SB (SW 10355 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 718 3 2 0 0 [2,7,9,1])) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 20838 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20874 0 2 1 3 [1,0,2,6,7,3,4,5,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22699 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 4683 2 0 3 0 [4,6,7,3,1,0,2,5])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 589 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1375 1 3 0 0 [0,0,3,5,2,8])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20875 0 2 1 3 [1,0,2,6,7,3,4,5,8,9]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22763 3 2 0 1 [9,8,7,6,2,1,0,5,4,3]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1337 2 3 0 0 [4,4,6,7,5,9])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 20839 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20876 0 2 1 3 [1,0,2,5,6,3,4,7,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22676 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 6 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 4365 0 2 3 0 [3,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20871 0 2 1 3 [1,0,2,5,6,7,3,4,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22687 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 6 0)) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 7695 0 3 2 0 [3,0,2,4,8,9,5,7,6])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 3122 2 1 3 0 [1,5,6,4,2,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 20841 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20872 0 2 1 3 [1,0,2,5,6,7,3,4,8,9]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23435 2 1 3 0 [6,7,5,3,4,9,8,1,0,2]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 4523 3 0 2 0 [4,9,8,0,3,7,6])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (SB (SW 10359 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7908 1 2 3 0 [0,3,4,1,5,7,2,9,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20873 0 2 1 3 [1,0,2,5,6,3,4,7,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22679 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 9 0))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 5594 2 0 3 0 [3,6,5,0,2,4,9,7])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10407 1 2 3 0 [0,3,4,1,6,5,2,8,9,7])) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 20843 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20880 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23621 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (SB (SW 5526 1 2 0 0 [8,5,4,3,9,6,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 589 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 3069 1 2 3 0 [0,3,4,5,1,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20881 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23446 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (SB (SW 4300 2 1 0 0 [9,6,5,3,8,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 20845 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20882 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23450 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 10406 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20877 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23442 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 6 0)) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))))) (DF 2) (SB (SW 992 1 2 0 0 [8,4,9,9,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 3044 1 3 2 0 [0,4,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,3,1,1,6])) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 20847 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20878 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23439 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 2) (SB (SW 10386 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (SB (SW 10360 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,9,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20879 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23460 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 9 0) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 2) (SB (SW 992 1 2 0 0 [8,4,9,9,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 20849 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20897 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)) (DG 6 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23455 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22554 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (SB (SW 7790 3 1 0 0 [6,9,8,7,3,2,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 3063 1 3 2 0 [0,2,4,3,7,1])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 20851 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20895 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 6 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22388 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (SB (SW 4274 3 1 0 0 [6,9,8,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5525 1 2 3 0 [0,2,3,4,1,6,9,7])) (DF 0)) (SB (SW 589 2 1 0 0 [9,6,8,3])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (SB (SW 1074 3 2 0 0 [4,8,9,3,6])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 20852 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20896 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)) (DG 6 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23008 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (SB (SW 4954 3 1 0 0 [6,9,8,7,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 2 3 0 0 [1,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4169 1 2 3 0 [0,2,3,4,1,6,7])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 4170 1 2 0 0 [8,4,3,2,9,5,7])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 20853 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20900 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23635 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)))) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22564 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1367 2 1 0 0 [9,9,6,8,3,4]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1367 2 1 0 0 [9,9,6,8,3,4]))) (BP 2 (DG 1 1) (DN (SW 5691 1 2 0 0 [8,4,3,2,9,5,7,1])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (SB (SW 8253 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 589 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,4,7])) (DF 0)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 20854 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20898 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22677 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))))) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 6 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4171 1 2 3 0 [0,2,3,4,5,6,9])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (SB (SW 740 0 3 0 0 [2,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20899 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23619 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)))) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 6 1) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,4,7])) (DF 0)) (DF 4) (SB (SW 4170 1 2 0 0 [8,4,3,2,9,5,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 20855 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20891 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1)) (DG 6 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23422 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22303 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 3311 3 1 2 0 [7,8,9,2,6,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,2,1,1,5])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (SB (SW 10326 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl84_ok : checkNarSlice certNarTbl 20857 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20889 0 2 1 3 [1,0,4,5,6,2,3,7,9,8]))) (DG 6 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22386 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (SB (SW 4358 0 2 3 0 [2,0,1,5,3,7,8])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 4285 2 1 3 0 [1,5,6,2,3,8,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,2,1,1,5])) (DF 0)) (SB (SW 5517 1 0 2 0 [8,2,7,0,1,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (SB (SW 589 3 1 0 0 [6,9,5,3])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl85_ok : checkNarSlice certNarTbl 20858 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20890 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1)) (DG 6 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22973 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 722 2 3 0 0 [1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,2,1,1,5])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 992 1 2 0 0 [8,3,9,9,5])) (DF 3) (DF 3) (DF 3)) (SB (SW 607 3 1 0 0 [6,9,5,3])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 20859 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 20894 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 23453 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)))) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 22397 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 7889 2 1 0 0 [9,6,5,4,8,3,2,7,0]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 5532 2 1 0 0 [9,6,5,4,8,3,2,7]))) (BP 2 (DG 1 1) (DN (SW 845 2 1 0 0 [9,9,5,8,3])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 954 2 3 0 0 [1,1,4,6,9])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,3,7])) (DF 0)) (SB (SW 7860 1 0 3 0 [5,2,3,4,1,6,8,7,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 20860 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20892 0 2 1 3 [1,0,4,5,6,2,3,7,9,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22674 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))))) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 6 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (SB (SW 740 0 3 0 0 [2,3,7,8])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 992 1 2 0 0 [0,2,1,1,5])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 9) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 20893 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 23441 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)))) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 6 1) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,3,7])) (DF 0)) (DF 3) (SB (SW 992 1 2 0 0 [8,3,9,9,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 9) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl88_ok : checkNarSlice certNarTbl 20861 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21394 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23760 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 7 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 7 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 10387 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 4342 3 1 0 0 [7,9,8,4,3,6,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 607 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5528 1 2 3 0 [0,3,4,5,1,6,7,2])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21393 0 3 2 1 [2,1,0,7,9,8,6,5,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23754 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 6 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 1367 1 3 0 0 [5,5,4,6,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 5542 1 2 0 0 [8,4,3,9,5,6,7,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 597 3 1 0 0 [2,7,8,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 3 0 0 [0,0,3,2,8,7])) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 20863 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21392 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23757 2 3 1 0 [7,6,5,9,8,3,4,1,2,0])) (DG 2 1)) (DG 7 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 7 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (SB (SW 10388 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 7891 1 3 0 0 [6,3,4,7,9,8,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4183 1 2 3 0 [0,3,1,6,5,7,2])) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 20865 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21435 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DN (SW 21452 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21466 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 23980 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 2601 0 2 3 0 [1,2,6,7,9])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 607 2 1 0 0 [9,7,8,4])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 10387 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2)) (DF 1) (SB (SW 756 0 3 0 0 [6,1,2,7])) (DF 1) (DF 1) (SB (SW 10930 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 607 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7889 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 20866 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21432 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])) (DN (SW 21449 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21460 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 19189 2 1 0 3 [6,5,7,3,4,1,0,2,9])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 2601 0 2 3 0 [1,2,5,7,9])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 597 2 1 0 0 [9,7,6,8])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1367 1 2 0 0 [8,8,4,9,6,7])) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)) (DF 1) (SB (SW 756 0 3 0 0 [5,1,2,7])) (DF 1) (DF 1) (SB (SW 10408 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 597 2 1 0 0 [1,5,6,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,3,1,6,5])) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 20867 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21433 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DN (SW 21450 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21952 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])) (DN (SW 23893 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 17217 1 2 3 0 [3,4,6,7,5,8,0,1,2])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 4157 1 2 0 0 [9,3,7,5,8,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 10388 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (SB (SW 756 0 3 0 0 [5,1,2,7])) (DF 1) (DF 1) (SB (SW 10392 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5542 1 2 3 0 [0,3,4,1,6,5,2,8])) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 20868 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21436 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])) (DN (SW 21453 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21603 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DN (SW 23895 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DN (SW 23099 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 4955 2 1 0 0 [9,7,6,5,3,8,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 4342 2 1 0 0 [9,7,6,5,3,8,2])) (DF 2)) (DF 1) (SB (SW 999 1 3 0 0 [6,6,4,5,7])) (DF 1) (DF 1) (SB (SW 10390 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 10048 2 1 3 0 [1,6,7,0,4,3,5,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7888 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 20869 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21434 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 21454 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21451 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 23897 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DN (SW 23100 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 3083 1 0 3 0 [5,4,3,1,2,6])) (DF 1) (DF 1) (SB (SW 10394 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 607 2 1 0 0 [9,6,8,4])) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 5542 1 2 0 0 [8,4,3,9,5,6,7,2])) (DF 2)) (DF 0) (SB (SW 10049 2 1 3 0 [1,5,6,0,4,3,2,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7891 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 20870 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21452 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23980 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 2 3 0 [1,2,6,7,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5645 2 0 1 0 [9,6,1,2,0,8,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 792 2 0 0 0 [7,6,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 3338 1 0 3 0 [4,3,5,1,2,9])) (DF 1) (DF 1) (SB (SW 471 1 3 0 0 [4,5,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 607 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5530 1 2 3 0 [0,3,4,5,1,6,7,9])) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 20871 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21453 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23895 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23099 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5643 2 1 0 0 [9,6,4,5,3,8,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4302 2 1 0 0 [9,6,5,3,8,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 1000 1 3 0 0 [6,6,4,5,7])) (DF 1) (DF 1) (SB (SW 471 1 3 0 0 [4,5,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 6926 2 1 3 0 [1,6,7,0,3,5,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 20872 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21454 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23897 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23100 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10647 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3162 2 1 0 0 [9,8,3,7,1,2])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 3084 1 0 3 0 [5,4,3,1,2,6])) (DF 1) (DF 1) (SB (SW 711 1 3 0 0 [5,6,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 10050 2 1 3 0 [1,5,6,0,4,3,2,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 20873 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21449 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19189 2 1 0 3 [6,5,7,3,4,1,0,2,9])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 2 3 0 [1,2,5,7,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1002 2 1 0 0 [9,9,6,8,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 792 2 0 0 0 [7,5,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)) (DF 1) (SB (SW 3892 1 0 3 0 [6,3,4,5,1,2,7])) (DF 1) (DF 1) (SB (SW 711 1 3 0 0 [6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 597 2 1 0 0 [1,5,6,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,3,1,6,5])) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 20874 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21450 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23893 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17217 1 2 3 0 [3,4,6,7,5,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5703 1 2 0 0 [9,4,3,6,7,5,8,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 792 2 0 0 0 [7,5,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (SB (SW 1000 1 3 0 0 [6,6,3,4,7])) (DF 1) (DF 1) (SB (SW 10395 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 3 0 0 [0,2,9,8])) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 20875 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21451 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23897 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23100 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1002 2 1 0 0 [9,9,6,8,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 730 2 0 0 0 [9,5,7,2])) (DG 1 1)) (BP 2 (DN (SW 689 0 2 0 0 [7,2,9,5])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 3086 1 3 0 0 [6,3,4,9,7,5])) (DF 1) (DF 1) (SB (SW 471 1 3 0 0 [3,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 20876 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21440 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17350 3 2 1 0 [9,8,7,6,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 5859 3 1 0 0 [7,8,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 607 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1375 1 3 0 0 [0,0,3,5,2,8])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21441 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23228 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 7897 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4174 1 2 3 0 [0,3,4,5,1,6,7])) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 20877 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 21442 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23174 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 7901 1 0 3 0 [5,4,3,0,1,2,6,8,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5533 1 2 3 0 [0,3,4,1,5,6,8,9])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21437 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23181 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 7911 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 597 2 1 0 0 [1,5,6,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,3,1,6,5])) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 20879 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21438 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23568 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 1375 1 3 0 0 [6,6,3,4,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7909 1 2 3 0 [0,3,4,1,6,5,7,2,9])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21439 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23177 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 9 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (SB (SW 7903 1 3 0 0 [6,3,4,8,9,7,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7910 1 2 3 0 [0,3,4,1,6,5,2,8,9])) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 20881 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21446 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23833 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 10387 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 472 1 3 0 0 [4,5,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 607 2 1 0 0 [1,6,0,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5532 1 2 3 0 [0,3,4,5,1,6,7,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21447 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23859 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 4342 2 1 0 0 [9,7,6,5,3,8,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 472 1 3 0 0 [4,5,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 20883 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21448 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23826 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 712 1 3 0 0 [5,6,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 5542 1 2 0 0 [8,4,3,9,5,6,7,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21443 0 2 1 3 [1,0,2,5,6,7,3,4,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23831 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 1367 1 2 0 0 [8,8,4,9,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 712 1 3 0 0 [6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 597 2 1 0 0 [1,5,6,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,3,1,6,5])) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 20885 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21444 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23891 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 10388 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 5539 1 3 0 0 [6,3,4,7,8,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,9,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21445 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23829 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 9 0) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (SB (SW 472 1 3 0 0 [3,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 2) (SB (SW 7891 1 2 0 0 [8,4,3,9,6,5,7,0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 20887 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21463 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23894 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23092 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 999 3 0 0 0 [6,6,9,7,5])) (DF 1) (DF 1) (SB (SW 4166 3 1 0 0 [6,9,8,7,3,5,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 3065 1 3 2 0 [0,2,4,3,7,1])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 20889 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21461 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22975 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 6 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 4300 3 1 0 0 [6,8,3,2,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7884 1 3 2 0 [0,2,4,3,8,7,9,1,6])) (DF 0)) (SB (SW 607 2 1 0 0 [9,6,8,3])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21462 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23755 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (DG 6 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 4342 3 1 0 0 [6,9,8,3,2,5,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5529 1 3 2 0 [0,2,4,3,8,7,9,5])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 7889 1 2 0 0 [8,4,3,2,9,6,5,7,1])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 20890 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21466 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23980 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2601 3 2 0 0 [9,7,6,5,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5644 2 0 1 0 [9,5,7,1,0,8,3,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5647 2 0 1 0 [9,5,7,1,0,8,3,4])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (SB (SW 757 0 3 0 0 [5,6,7,9])) (DF 1) (DF 1) (SB (SW 471 1 3 0 0 [3,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 607 2 1 0 0 [1,5,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,4,7])) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 20892 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21464 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23175 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 8097 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4181 1 2 3 0 [0,3,4,1,5,6,9])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21465 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23827 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 472 1 3 0 0 [3,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,4,7])) (DF 0)) (DF 4) (SB (SW 7889 1 2 0 0 [8,4,3,2,9,6,5,7,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 20893 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21457 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23885 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 17209 3 2 1 0 [9,8,7,6,5,4,2,1,0])) (DG 3 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 597 2 1 0 0 [1,4,5,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,2,1,5,4])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 1) (SB (SW 714 3 1 0 0 [6,9,8,5])) (DF 1) (DF 1) (SB (SW 10382 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl112_ok : checkNarSlice certNarTbl 20895 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21455 0 2 1 3 [1,0,4,5,6,2,3,7,9,8]))) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22972 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 6 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 597 2 1 0 0 [1,4,5,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,2,1,5,4])) (DF 0)) (SB (SW 597 2 1 0 0 [9,6,5,8])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 10405 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21456 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23753 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1)) (DG 6 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 688 2 3 0 0 [1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,2,1,5,4])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 1367 1 2 0 0 [8,8,3,9,5,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 5542 1 3 0 0 [5,3,2,6,8,9,4,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl113_ok : checkNarSlice certNarTbl 20896 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21460 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 19189 2 1 3 0 [5,6,4,3,2,9,8,7,1])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 2601 3 2 0 0 [9,7,6,4,1])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1002 2 1 0 0 [9,9,5,8,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1002 2 1 0 0 [9,9,5,8,3])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 597 2 1 0 0 [1,4,5,0])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,3,7])) (DF 0)) (DF 1) (SB (SW 757 0 3 0 0 [4,6,7,9])) (DF 1) (DF 1) (SB (SW 711 1 3 0 0 [5,6,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl114_ok : checkNarSlice certNarTbl 20898 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21458 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 23172 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 6 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1367 1 2 0 0 [0,0,2,1,5,4])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 7912 1 0 3 0 [5,2,3,4,1,6,8,7,9])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21459 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23824 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 6 1) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,3,7])) (DF 0)) (DF 3) (SB (SW 1367 1 2 0 0 [8,8,3,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 712 1 3 0 0 [5,6,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl115_ok : checkNarSlice certNarTbl 20899 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 21994 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DN (SW 23478 1 3 0 2 [5,3,4,8,9,0,2,1,6,7]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 5 1) (DN (SW 22178 1 3 0 2 [5,3,4,8,9,0,2,1,6,7]))) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 756 0 2 0 0 [8,2,1,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11160 0 1 2 0 [8,2,0,1,3,5,4,9,6,7]))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (SB (SW 447 3 0 0 0 [5,8,0])) (DF 0) (DF 0) (DF 0) (SB (SW 10672 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 20901 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 20464 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DN (SW 23496 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 8 0) (DN (SW 22178 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))) (DG 2 0)))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (SB (SW 506 0 3 0 0 [0,2,8])) (DF 0) (DF 0) (DF 0) (SB (SW 4313 2 3 0 0 [4,6,9,8,3,1,2])) (DF 0)) (DF 2) (DF 2) (SB (SW 756 0 2 0 0 [7,2,1,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11130 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 20902 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 9 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 20451 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DN (SW 23479 1 3 2 0 [4,3,8,9,7,6,5,0,2,1]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22489 3 1 2 0 [8,9,7,4,3,6,5,2,0,1]))) (DG 2 0)))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (SB (SW 447 3 0 0 0 [4,7,0])) (DF 0) (DF 0) (DF 0) (SB (SW 9026 2 0 3 0 [3,6,5,0,2,4,9,7,8])) (DF 0)) (DF 2) (DF 2) (SB (SW 756 0 2 0 0 [7,2,1,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11105 1 2 0 0 [8,4,3,9,6,5,7,0,1,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 20903 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21851 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21853 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21854 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 21860 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21859 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23490 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 21864 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 24020 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 23487 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)))))) (DF 2) (SB (SW 10345 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 10390 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2)) (DF 1) (SB (SW 10751 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 10930 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1)) (DF 0) (DF 0) (SB (SW 1090 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 0) (SB (SW 11165 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0)) (DF 0) (SB (SW 10344 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10389 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 20904 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21852 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21855 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21856 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DN (SW 21861 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21857 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DN (SW 21867 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 21862 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DN (SW 24021 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DN (SW 23498 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)))))) (DF 1) (SB (SW 10352 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 10394 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)) (DF 0) (DF 0) (SB (SW 1091 0 2 0 0 [3,0,1,4,5])) (DF 0) (DF 0) (DF 0) (SB (SW 11166 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0)) (DF 2) (SB (SW 10364 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 10408 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2)) (DF 0) (SB (SW 10350 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10392 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 20905 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21853 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21860 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23490 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 24020 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23487 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 10700 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 10706 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10705 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 10714 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 10752 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 471 1 3 0 0 [4,5,9])) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 11023 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0)) (DF 0) (SB (SW 7808 1 3 2 0 [0,3,5,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10391 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 20906 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21854 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21860 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21864 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 24020 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23487 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 10933 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DN (SW 10934 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10935 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DN (SW 11200 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 10348 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 471 1 3 0 0 [4,5,9])) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 11058 3 0 2 0 [5,8,9,3,2,0,1,4,7,6])) (DF 0)) (DF 0) (SB (SW 10346 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 20907 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21855 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21861 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21867 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 24021 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23498 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 10719 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DN (SW 10721 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10722 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DN (SW 10723 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 5679 0 1 2 0 [7,2,0,1,8,3,4,6])))) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 10353 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 711 1 3 0 0 [5,6,8,9])) (DF 1)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (SB (SW 11167 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0)) (DF 0) (SB (SW 10351 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 20908 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21856 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21861 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21862 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 24021 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DN (SW 23498 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 10710 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DN (SW 10712 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10717 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DN (SW 10718 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11026 3 2 0 0 [4,8,9,7,6,5,3,2,1,0])) (DF 0)) (DF 1) (SB (SW 7859 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 711 1 3 0 0 [6,7,8,9])) (DF 1)) (DF 0) (SB (SW 7808 1 3 2 0 [0,3,4,2,8,9,1,7,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10395 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 20909 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21857 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21862 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21867 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 24021 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23498 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10707 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DN (SW 10715 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10709 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DN (SW 10716 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 10355 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 471 1 3 0 0 [3,4,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11016 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0)) (DF 0) (SB (SW 7860 1 2 3 0 [0,3,4,1,5,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 20910 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21887 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21909 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22682 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23567 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 5859 3 1 0 0 [7,8,4,3,6,2,0,1])) (DF 1)) (DF 0) (DF 0) (SB (SW 740 2 3 0 0 [4,5,9,8])) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 10349 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1375 1 3 0 0 [0,0,3,5,2,8])) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 20911 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21888 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21908 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21919 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23637 3 0 2 1 [8,9,2,1,0,7,6,5,3,4])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 7897 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DF 1)) (DF 0) (DF 0) (SB (SW 1091 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7895 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 20912 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 21889 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21911 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21925 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23563 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 7901 1 0 3 0 [5,4,3,0,1,2,6,8,7])) (DF 1)) (DF 0) (DF 0) (SB (SW 1091 0 2 0 0 [3,0,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7899 1 2 3 0 [0,3,4,1,5,6,2,8,9])) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 20913 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21890 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21910 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21913 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23570 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 5727 0 2 3 0 [3,0,1,2,6,4,9,8])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 7911 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DF 1)) (DF 0) (SB (SW 10359 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1375 1 3 0 0 [0,0,3,4,2,8])) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 20914 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21891 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21912 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21953 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23562 3 1 0 2 [8,7,9,4,3,2,0,1,6,5])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 7903 1 3 0 0 [6,3,4,8,9,7,5,0,1])) (DF 1)) (DF 0) (DF 0) (SB (SW 740 2 3 0 0 [3,4,9,8])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7912 1 2 3 0 [0,3,4,1,5,2,8,9,7])) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 20915 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21892 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21932 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23192 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23909 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 10390 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 472 1 3 0 0 [4,5,9])) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 7806 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7898 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 20916 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21893 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21931 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21940 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19423 3 0 2 1 [8,9,2,1,0,7,5,3,4])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 10930 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 472 1 3 0 0 [4,5,9])) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 20917 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21894 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21929 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21946 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19251 3 1 0 2 [8,7,9,3,4,2,0,1,6])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 712 1 3 0 0 [5,6,8,9])) (DF 1)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 2) (SB (SW 10408 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 20918 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21895 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21933 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21934 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23911 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 10394 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 712 1 3 0 0 [6,7,8,9])) (DF 1)) (DF 0) (SB (SW 10360 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5539 1 3 2 0 [0,3,4,2,9,1,6,5])) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 20919 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21896 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21930 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21954 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23907 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 472 1 3 0 0 [3,4,9])) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 10392 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 20920 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 20465 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23477 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 5 1) (DN (SW 22177 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 999 1 2 0 0 [8,8,5,4,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11098 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (SB (SW 506 0 3 0 0 [0,2,8])) (DF 0) (DF 0) (DF 0) (SB (SW 4313 2 3 0 0 [4,7,9,8,3,1,2])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl136_ok : checkNarSlice certNarTbl 20921 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 20461 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DN (SW 23480 1 3 0 2 [4,3,8,9,0,2,1,6,7,5]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (BP 3 (DG 4 1) (DN (SW 22491 3 1 2 0 [8,9,4,3,7,6,5,2,0,1]))) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 3083 1 0 2 0 [8,4,3,2,1,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11107 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))) (DF 0) (DF 0) (SB (SW 447 3 2 0 0 [4,9,6])) (DF 0) (DF 0) (DF 0) (SB (SW 6075 0 2 3 0 [3,0,1,2,5,6,7,8])) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23477 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DN (SW 22177 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11098 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 4315 2 3 0 0 [4,7,9,8,3,1,2])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 20922 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23478 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DN (SW 22178 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11160 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 10674 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23496 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DN (SW 22178 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1)) (DG 2 0)))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (SB (SW 4315 2 3 0 0 [4,6,9,8,3,1,2])) (DF 0)) (DF 2) (DF 2) (SB (SW 11130 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 20924 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23480 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (BP 3 (DN (SW 22180 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11107 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 6078 0 2 3 0 [3,0,1,2,5,6,7,8])) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 9 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23479 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 22177 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1)) (DG 2 0)))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 9027 2 0 3 0 [3,6,5,0,2,4,9,7,8])) (DF 0)) (DF 2) (DF 2) (SB (SW 11105 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 20926 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22431 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (SB (SW 214 0 3 0 0 [3,2])) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22564 1 3 0 2 [5,3,4,8,9,0,2,1,6,7]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (SB (SW 214 0 3 0 0 [3,2])) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 20928 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22397 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (DG 2 0)))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 0) (SB (SW 214 0 3 0 0 [3,2])) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22556 3 1 2 0 [8,9,4,3,7,6,5,2,0,1]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 214 0 3 0 0 [3,2])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 20930 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 9 1) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 16168 3 1 2 0 [8,9,7,4,3,6,5,2,1]))) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (SB (SW 222 0 3 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23099 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 7 0) (DN (SW 2553 1 0 2 0 [5,3,4,2,7])))) (DG 0 1)) (DL 8)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 20932 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 23100 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (BP 3 (DG 4 1) (DG 2 1)) (DG 2 0)))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 7 0) (DN (SW 3052 1 0 2 0 [8,3,2,1,9,6])))) (DG 0 1)) (DL 8)))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 20934 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21858 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 6 0)) (BS 3 (BP 3 (DN (SW 21863 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 21863 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)) (BS 3 (BP 3 (DN (SW 24016 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (BP 3 (DN (SW 23476 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 23476 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1)) (BP 3 (DN (SW 22176 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1))))) (DG 0 1)))))) (DF 1) (SB (SW 7790 3 1 0 0 [6,9,8,7,3,2,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 4166 3 1 0 0 [6,9,8,7,3,5,1])) (DF 1)) (DF 0) (SB (SW 7790 1 3 2 0 [0,2,4,3,7,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4166 1 3 2 0 [0,2,4,3,7,1,5])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (SB (SW 11097 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11097 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 20935 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20937 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 6 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 21947 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 7 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21025 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 6 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 23451 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (BP 3 (DG 4 1) (DN (SW 16168 3 1 0 2 [8,7,9,4,2,0,1,6,5])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (SB (SW 4274 3 1 0 0 [6,9,8,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 4300 3 1 0 0 [6,8,3,2,5,0,1])) (DF 1)) (DF 0) (SB (SW 4591 1 3 2 0 [2,4,3,8,7,9,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 10384 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0)) (SB (SW 10344 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (SB (SW 1090 0 2 0 0 [2,0,1,3,5])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 20936 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21504 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)) (BS 3 (BP 3 (DN (SW 21948 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 21597 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)) (BS 3 (BP 3 (DN (SW 23892 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (BP 3 (DN (SW 12051 3 1 0 2 [8,7,9,2,3,0,1])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (SB (SW 4954 3 1 0 0 [6,9,8,7,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 4342 3 1 0 0 [6,9,8,3,2,5,1])) (DF 1)) (DF 0) (SB (SW 4157 1 3 2 0 [0,4,7,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7890 1 3 2 0 [0,2,4,3,8,7,9,1,5])) (DF 0)) (DF 4) (SB (SW 756 2 0 0 0 [9,6,5,7])) (DF 4) (DF 4) (SB (SW 10389 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl146_ok : checkNarSlice certNarTbl 20937 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21859 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21864 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23490 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 24020 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23497 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1))))) (DG 0 1)))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10699 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DN (SW 10703 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10704 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DN (SW 10713 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (SB (SW 8253 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 471 1 3 0 0 [3,4,9])) (DF 1)) (DF 0) (SB (SW 10347 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,4,7])) (DF 0)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11015 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0))
]
private theorem sl147_ok : checkNarSlice certNarTbl 20938 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21897 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21949 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22680 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])))) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23561 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 8097 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7896 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (SB (SW 740 0 3 0 0 [2,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl148_ok : checkNarSlice certNarTbl 20939 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21898 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21950 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23184 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 23906 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 472 1 3 0 0 [3,4,9])) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,4,7])) (DF 0)) (DF 4) (SB (SW 10389 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 20940 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (DG 7 1) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (BP 3 (DN (SW 20450 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DN (SW 23476 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22488 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 6) (DF 4) (SB (SW 756 2 0 0 0 [9,6,5,7])) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 11097 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (DF 0) (DF 0) (SB (SW 447 3 0 0 0 [4,7,0])) (DF 0) (DF 0) (DF 0) (SB (SW 5653 0 2 3 0 [2,0,3,5,4,7,9,8])) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (DG 7 1) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (BP 3 (DN (SW 23476 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 22176 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1)) (DG 4 0)))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 4) (DF 4) (SB (SW 11097 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 5652 0 2 3 0 [2,0,3,5,4,7,9,8])) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 20941 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (DG 7 1) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 16168 3 1 0 2 [8,7,9,4,2,0,1,6,5]))) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (SB (SW 214 2 3 0 0 [3,6])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 20943 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21860 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24020 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23487 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 10706 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10714 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DG 5 0) (BP 3 (DN (SW 10934 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 11200 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11033 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0)) (DF 0) (SB (SW 7809 1 3 2 0 [0,3,5,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 2 0 0 [3,4,6])) (DF 0))
]
private theorem sl152_ok : checkNarSlice certNarTbl 20944 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21861 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24021 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23498 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10712 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 10718 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 10721 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10723 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 5679 0 1 2 0 [7,2,0,1,8,3,4,6])) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11036 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0)) (DF 0) (SB (SW 7809 1 2 3 0 [0,3,4,1,5,6,2,9,7])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 704 3 2 0 0 [2,7,9,6])) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 20945 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21862 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24021 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23498 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10717 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10718 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 10715 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 10716 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11020 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0)) (DF 0) (SB (SW 1120 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 2 0 0 [0,1,6,5])) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 20946 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21909 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23567 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 5480 3 1 0 0 [7,9,8,4,3,6,2,1])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 776 0 3 0 0 [6,1,2,9])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 10354 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 337 2 3 0 0 [1,6,7])) (DF 0))
]
private theorem sl155_ok : checkNarSlice certNarTbl 20947 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21908 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23637 3 0 2 1 [8,9,2,1,0,7,6,5,3,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 5705 1 0 3 0 [6,4,3,5,0,1,2,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 473 3 0 0 0 [9,8,1])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5534 1 2 3 0 [0,3,4,5,1,7,2,9])) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 20948 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21911 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23563 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 2 1) (DN (SW 6239 3 1 0 0 [9,8,7,4,3,2,0,1])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5535 1 2 3 0 [0,3,4,1,6,2,8,9])) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 20949 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21910 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23570 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 4349 1 0 3 0 [6,3,4,5,1,2,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 776 0 3 0 0 [5,1,2,9])))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 0 1))))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 5510 1 3 2 0 [0,3,4,2,8,9,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 337 2 3 0 0 [1,5,7])) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 20950 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21913 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23570 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 10567 3 1 0 0 [7,9,8,6,4,3,5,2,0,1])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 707 3 0 0 0 [7,8,5,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 337 2 3 0 0 [1,5,7])) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 20951 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21912 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23562 3 1 0 2 [8,7,9,4,3,2,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 4350 1 3 0 0 [6,4,9,7,5,2,1])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 355 3 2 0 0 [2,9,5])) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 20952 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21932 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23909 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DG 5 0) (BP 3 (DN (SW 8711 0 1 3 0 [6,1,0,2,3,4,5,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 4248 3 1 0 0 [7,8,4,3,6,2,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 471 1 2 0 0 [5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (SB (SW 7807 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 2 0 0 [3,4,6])) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 20953 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21931 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19423 3 0 2 1 [8,9,2,1,0,7,5,3,4])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DG 5 0) (BP 3 (DN (SW 8100 3 0 1 0 [7,9,8,1,0,6,5,3,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 0 0 0 [7,8,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 471 1 2 0 0 [5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [3,5,8])) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 20954 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21929 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19251 3 1 0 2 [8,7,9,3,4,2,0,1,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10711 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 0 0 0 [6,7,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 2) (SB (SW 711 1 2 0 0 [8,9,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 20955 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21933 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23911 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 10720 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 3177 1 3 0 0 [6,4,3,5,2,1])) (DG 2 1))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 711 1 2 0 0 [8,9,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (SB (SW 7821 1 3 2 0 [0,3,4,2,9,1,6,7,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 2 0 0 [0,1,6,5])) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 20956 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21934 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23911 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 5589 3 1 0 0 [7,9,8,6,4,3,5,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 0 0 0 [7,8,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 471 1 2 0 0 [4,3,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 473 2 3 0 0 [5,7,8])) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 20957 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21930 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23907 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 6249 0 1 3 0 [1,0,2,3,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 1129 0 3 0 0 [5,1,2,7,9])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 10395 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 20958 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 20465 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23477 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 22177 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5772 3 1 0 0 [7,9,8,4,3,6,2,1])) (DG 9 0)) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (SB (SW 1000 1 2 0 0 [8,8,5,4,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11025 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 4518 0 2 3 0 [3,0,1,2,6,7,8])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 20959 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 21994 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DN (SW 23478 1 3 0 2 [5,3,4,8,9,0,2,1,6,7]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 22178 1 3 0 2 [5,3,4,8,9,0,2,1,6,7]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3183 1 3 0 0 [6,7,9,8,0,1])) (DG 9 0)) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (SB (SW 3338 1 0 2 0 [5,3,4,2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11012 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11039 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 20960 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 20464 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DN (SW 23496 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 8 0) (DN (SW 22178 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3183 1 3 0 0 [5,6,9,7,0,1])) (DG 9 0)) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 6065 2 3 0 0 [4,6,9,8,7,3,1,2])) (DF 0)) (DF 2) (DF 2) (SB (SW 3892 1 0 2 0 [8,3,4,7,2,1,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11009 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 20961 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 20461 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DN (SW 23480 1 3 0 2 [4,3,8,9,0,2,1,6,7,5]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22491 3 1 2 0 [8,9,4,3,7,6,5,2,0,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4351 1 0 3 0 [6,3,5,1,2,7,9])) (DG 9 0)) (DG 2 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 4 1) (DG 9 0)) (DG 2 0)) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (SB (SW 3084 1 0 2 0 [8,4,3,2,1,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10998 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (SB (SW 4518 0 2 3 0 [3,0,1,2,5,7,8])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 20962 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 20461 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])) (DN (SW 23480 1 3 2 0 [4,3,9,8,6,7,5,0,2,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22491 3 1 0 2 [9,8,4,3,2,0,1,7,6,5]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5683 1 3 0 0 [6,3,4,7,9,8,5,1])) (DN (SW 8116 0 3 1 0 [5,1,2,7,8,9,6,4,3]))) (DG 2 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (SB (SW 3086 1 2 0 0 [9,4,3,7,5,8])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11109 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 6020 2 0 3 0 [3,6,5,7,1,0,2,9])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 20963 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 20451 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DN (SW 23479 1 3 2 0 [4,3,8,9,7,6,5,0,2,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22489 3 1 2 0 [8,9,7,4,3,6,5,2,0,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4345 1 3 0 0 [6,4,9,7,5,2,1])) (DG 9 0)) (DG 2 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 8900 2 0 3 0 [3,6,5,0,2,4,9,7,8])) (DF 0)) (DF 2) (DF 2) (SB (SW 1000 1 2 0 0 [8,8,4,3,9])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11057 2 1 0 0 [9,6,5,8,3,4,7,1,0,2]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23477 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22177 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11025 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 4520 0 2 3 0 [3,0,1,2,6,7,8])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 20964 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23478 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22178 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11012 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11046 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23496 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22178 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 6073 2 3 0 0 [4,6,9,8,7,3,1,2])) (DF 0)) (DF 2) (DF 2) (SB (SW 11009 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl173_ok : checkNarSlice certNarTbl 20966 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23480 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22180 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 10998 2 1 0 0 [9,7,6,5,8,4,3,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 4520 0 2 3 0 [3,0,1,2,5,7,8])) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23480 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22180 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8116 0 3 1 0 [5,1,2,7,8,9,6,4,3])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (SB (SW 11109 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 6023 2 0 3 0 [3,6,5,7,1,0,2,9])) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 20968 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23479 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22177 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 8901 2 0 3 0 [3,6,5,0,2,4,9,7,8])) (DF 0)) (DF 2) (DF 2) (SB (SW 11057 2 1 0 0 [9,6,5,8,3,4,7,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22431 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 5955 3 1 0 0 [7,8,5,4,3,6,2,1]))) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl175_ok : checkNarSlice certNarTbl 20970 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22564 1 3 0 2 [5,3,4,8,9,0,2,1,6,7]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 5 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 2494 1 3 0 0 [6,7,8,0,1]))) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22397 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 845 3 1 0 0 [6,6,8,5,4]))) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 20972 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22556 3 1 2 0 [8,9,4,3,7,6,5,2,0,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 3180 1 0 3 0 [6,3,5,1,2,7]))) (DG 2 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22556 3 1 0 2 [9,8,4,3,2,0,1,7,6,5]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 774 0 3 0 0 [5,1,2,8]))) (DG 2 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 20974 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 16168 3 1 2 0 [8,9,7,4,3,6,5,2,1]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 774 0 3 0 0 [5,1,2,7]))) (DG 2 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23099 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 5 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2553 1 0 2 0 [5,3,4,2,7])) (DG 1 1))) (DG 0 1)) (DL 8)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl178_ok : checkNarSlice certNarTbl 20976 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23100 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3052 1 0 2 0 [8,3,2,1,9,6])) (DG 1 1))) (DG 0 1)) (DL 8)))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23100 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 9))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3052 1 2 0 0 [9,3,7,5,8,0])) (DG 1 1))) (DG 0 1)) (DL 9)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 689 0 3 0 0 [5,1,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl179_ok : checkNarSlice certNarTbl 20978 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21863 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 24016 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (BP 3 (DN (SW 23476 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23476 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1)) (BP 3 (DN (SW 22176 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10688 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10693 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DG 4 1)) (BP 3 (DG 9 0) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (SB (SW 5505 1 3 2 0 [0,2,4,3,7,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 2 0 0 [2,3,5])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (SB (SW 11022 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11056 2 3 0 0 [3,6,5,4,9,8,7,2,1,0])) (DF 0))
]
private theorem sl180_ok : checkNarSlice certNarTbl 20980 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21947 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 23451 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (BP 3 (DG 4 1) (DN (SW 16168 3 1 0 2 [8,7,9,4,2,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 7890 3 1 0 0 [6,9,8,7,4,3,2,5,1]))) (DG 7 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 472 3 0 0 0 [9,7,1]))) (BP 3 (DG 4 1) (DN (SW 770 3 0 0 0 [6,7,5,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (SB (SW 4592 1 3 2 0 [2,4,3,8,7,9,6])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 2 0 0 [2,3,5])) (DF 0)) (SB (SW 10346 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl181_ok : checkNarSlice certNarTbl 20981 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21948 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23892 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (BP 3 (DN (SW 12051 3 1 0 2 [8,7,9,2,3,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8041 3 1 0 0 [6,9,8,7,4,3,2,5,1])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 730 3 0 0 0 [6,7,5,1])) (DG 4 1)) (BP 3 (DG 9 0) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (SB (SW 3043 1 3 2 0 [0,4,7,9,1,6])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 2 0 0 [2,3,5])) (DF 0)) (DF 4) (SB (SW 757 0 2 0 0 [7,9,5,6])) (DF 4) (DF 4) (SB (SW 471 1 2 0 0 [4,3,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl182_ok : checkNarSlice certNarTbl 20982 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21864 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 24020 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23497 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 10935 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 11200 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10703 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10713 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 4)) (DF 0) (SB (SW 6231 1 3 2 0 [2,4,3,8,7,9,6,5])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 2 0 0 [2,3,5])) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11018 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0))
]
private theorem sl183_ok : checkNarSlice certNarTbl 20983 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21949 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23561 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 7735 3 1 0 0 [6,9,8,7,4,3,5,0,1])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 337 2 3 0 0 [1,5,6])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 20984 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21950 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23906 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 7990 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 356 3 0 0 0 [6,7,1])) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 2 0 0 [2,3,5])) (DF 0)) (DF 4) (SB (SW 471 1 2 0 0 [4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl185_ok : checkNarSlice certNarTbl 20985 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 20450 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DN (SW 23476 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22488 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 7 1) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1199 3 0 0 0 [6,6,9,7,5,1])) (DG 9 0)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 6) (DF 4) (SB (SW 757 0 2 0 0 [7,9,5,6])) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 11022 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 6051 2 0 3 0 [3,5,6,2,0,4,7,8])) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23476 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22176 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 4) (DF 4) (SB (SW 11022 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 6052 2 0 3 0 [3,5,6,2,0,4,7,8])) (DF 0))
]
private theorem sl186_ok : checkNarSlice certNarTbl 20986 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 16168 3 1 0 2 [8,7,9,4,2,0,1,6,5]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DG 7 1) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 770 3 0 0 0 [6,7,5,1]))) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0))
]
private theorem sl187_ok : checkNarSlice certNarTbl 20988 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21866 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 24017 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1)) (BP 3 (DN (SW 23479 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23477 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 6 1)) (BP 3 (DN (SW 22177 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10685 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DG 3 1)) (DG 7 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10690 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DG 3 1)) (BP 3 (DG 9 0) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DN (SW 8116 0 1 3 0 [4,1,0,5,2,3,6,8,9])) (DR 6)) (BP 3 (DG 9 0) (DR 6))) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11099 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0)) (DF 0) (SB (SW 10336 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 3 2 0 0 [7,9,4])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 10997 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DF 3))
]
private theorem sl188_ok : checkNarSlice certNarTbl 20989 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21951 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 23452 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (BP 3 (DG 3 1) (DN (SW 16168 3 1 0 2 [8,7,9,3,2,0,1,6,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 7888 3 1 0 0 [6,9,8,7,5,3,2,4,1]))) (DG 7 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 472 3 0 0 0 [9,7,1]))) (BP 3 (DG 3 1) (DN (SW 770 3 0 0 0 [6,7,4,1])))) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 4156 1 3 2 0 [0,3,8,7,9,5,6])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 786 2 3 0 0 [4,6,9,7])) (DF 0)) (SB (SW 10351 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3))
]
private theorem sl189_ok : checkNarSlice certNarTbl 20990 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21952 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23893 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1)) (BP 3 (DN (SW 17217 1 3 0 2 [3,2,8,7,9,1,5,6,4])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10644 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DG 3 1)) (DG 7 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 730 3 0 0 0 [6,7,4,1])) (DG 3 1)) (BP 3 (DG 9 0) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 3043 1 3 2 0 [0,3,7,9,1,6])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 711 1 2 0 0 [0,1,5,4])) (DF 0)) (DF 3) (SB (SW 757 0 2 0 0 [7,9,4,6])) (DF 3) (DF 3) (SB (SW 711 1 2 0 0 [8,9,5,6])) (DF 3) (DF 3) (DF 3))
]
private theorem sl190_ok : checkNarSlice certNarTbl 20991 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21867 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 24021 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23498 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 10709 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10716 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DG 3 0) (BP 3 (DN (SW 10722 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 3 0) (BP 3 (DN (SW 10723 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (DG 3 0) (BP 3 (DN (SW 5679 3 1 0 0 [6,9,8,7,5,3,2,1])) (DR 6))) (DG 0 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11019 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0)) (DF 0) (SB (SW 10356 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,3,7])) (DF 0))
]
private theorem sl191_ok : checkNarSlice certNarTbl 20992 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21953 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 23562 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 3009 3 0 1 0 [6,9,7,4,1,5])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 337 2 3 0 0 [1,4,6])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3))
]
private theorem sl192_ok : checkNarSlice certNarTbl 20993 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21954 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23907 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DG 3 0) (BP 3 (DN (SW 8146 1 0 3 0 [5,2,3,4,0,1,6,7,9])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 3 0) (BP 3 (DN (SW 356 3 0 0 0 [6,7,1])) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,3,7])) (DF 0)) (DF 3) (SB (SW 711 1 2 0 0 [8,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl193_ok : checkNarSlice certNarTbl 20994 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 7 1) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 20451 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DN (SW 23479 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22489 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DG 7 1) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1199 3 0 0 0 [6,6,9,7,4,1])) (DG 9 0)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 9 0)) (DG 3 0)) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 6086 0 2 3 0 [2,0,1,6,3,7,9,8])) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 6) (DF 3) (SB (SW 757 0 2 0 0 [7,9,4,6])) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 10997 2 1 0 0 [9,6,5,4,8,3,2,7,1,0]))),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 7 1) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23479 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22177 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 6 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 6087 0 2 3 0 [2,0,1,6,3,7,9,8])) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 3) (DF 3) (SB (SW 10997 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1))
]
private theorem sl194_ok : checkNarSlice certNarTbl 20995 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 7 1) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 16168 3 1 0 2 [8,7,9,3,2,0,1,6,4]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DG 7 1) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 770 3 0 0 0 [6,7,4,1]))) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 0 1))))))) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 7 1) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17217 1 3 0 2 [3,2,8,7,9,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 8))) (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 430 0 2 0 0 [7,1,9])) (DG 1 1))) (DG 0 1)) (DL 8)))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1))
]
private theorem sl195_ok : checkNarSlice certNarTbl 20997 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21899 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23546 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 773 3 2 0 0 [5,8,9,4])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1375 1 3 0 0 [0,0,3,5,2,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21900 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 18221 3 1 2 0 [8,9,7,4,3,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 5731 0 3 2 0 [3,0,2,1,7,8,9,5])) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1375 1 2 0 0 [0,0,3,4,1,5])) (DF 0))
]
private theorem sl196_ok : checkNarSlice certNarTbl 20999 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21901 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23543 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 773 2 3 0 0 [3,6,7,4])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 1127 2 3 0 0 [1,5,7,2,8])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 21902 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23631 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (SB (SW 7897 1 0 2 0 [8,5,3,4,0,2,1,9,6])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5536 1 2 3 0 [0,3,4,5,1,7,2,9])) (DF 0))
]
private theorem sl197_ok : checkNarSlice certNarTbl 21001 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 21903 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23557 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 2) (SB (SW 5859 2 1 0 0 [9,6,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [3,5,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21904 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23560 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 7911 1 0 2 0 [8,3,4,7,2,1,9,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 356 2 3 0 0 [1,6,7])) (DF 0))
]
private theorem sl198_ok : checkNarSlice certNarTbl 21003 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 21905 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23553 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))))) (DF 2) (SB (SW 7901 1 0 2 0 [8,4,3,0,2,1,9,6,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4177 1 3 2 0 [0,3,4,2,9,1,6])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 21906 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23550 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 2) (SB (SW 7903 1 2 0 0 [9,4,3,6,7,5,8,0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 356 2 3 0 0 [1,7,8])) (DF 0))
]
private theorem sl199_ok : checkNarSlice certNarTbl 21005 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 21907 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23569 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 2) (SB (SW 1375 1 2 0 0 [8,8,4,3,9,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21916 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 6 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23564 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 3067 1 3 2 0 [0,2,4,3,7,1])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl200_ok : checkNarSlice certNarTbl 21007 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21914 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 6 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22760 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4171 1 3 2 0 [0,2,4,3,7,9,6])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (SB (SW 1337 3 2 0 0 [4,4,8,9,3,6])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21915 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 6 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23225 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5531 1 3 2 0 [0,2,4,3,8,7,9,6])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 7895 1 0 2 0 [8,4,2,3,7,0,1,9,5])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl201_ok : checkNarSlice certNarTbl 21009 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 21919 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23637 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 4344 1 0 2 0 [8,4,2,3,7,1,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 5566 2 0 1 0 [9,6,5,7,8,3,2,4])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,4,7])) (DF 0)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21917 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23541 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4175 1 2 3 0 [0,2,3,4,1,6,8])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (SB (SW 740 0 3 0 0 [2,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl202_ok : checkNarSlice certNarTbl 21011 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 21918 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23627 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,4,7])) (DF 0)) (DF 4) (SB (SW 7895 1 0 2 0 [8,4,2,3,7,0,1,9,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21922 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 6 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23534 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4601 3 1 2 0 [7,8,9,2,6,5,4])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl203_ok : checkNarSlice certNarTbl 21013 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21920 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 6 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22675 2 3 1 0 [6,5,4,9,8,7,3,2,1,0]))) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (SB (SW 4365 0 3 2 0 [2,3,8,9,4,6,5])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 4172 1 3 2 0 [0,2,3,7,9,1,6])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21921 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 6 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23173 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 7893 1 3 2 0 [0,2,3,8,7,9,5,6,4])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 7899 1 0 2 0 [8,3,2,7,0,1,9,5,4])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl204_ok : checkNarSlice certNarTbl 21015 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 21925 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 23563 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 1 1) (DN (SW 5478 2 1 0 0 [9,6,5,8,3,2,7,1])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 5479 2 1 0 0 [9,6,5,8,3,2,7,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,3,7])) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21923 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 23544 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (SB (SW 740 0 3 0 0 [2,3,7,8])) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 5537 1 3 2 0 [0,2,3,8,7,9,5,6])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl205_ok : checkNarSlice certNarTbl 21017 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 21924 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 23552 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,3,7])) (DF 0)) (DF 3) (SB (SW 7899 1 0 2 0 [8,3,2,7,0,1,9,5,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21926 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23938 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 472 1 2 0 0 [5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 472 1 3 0 0 [4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 2 0 0 [3,4,6])) (DF 0))
]
private theorem sl206_ok : checkNarSlice certNarTbl 21019 sl206 = true := rfl

private def sl207 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21927 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23936 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 712 1 3 0 0 [5,6,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 2) (SB (SW 712 1 2 0 0 [8,9,5,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 3 0 0 [0,2,8,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21928 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12630 2 1 3 0 [6,7,5,3,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 472 1 2 0 0 [4,3,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 1) (SB (SW 5539 1 3 0 0 [6,3,4,7,8,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 2 0 0 [0,1,6,5])) (DF 0))
]
private theorem sl207_ok : checkNarSlice certNarTbl 21021 sl207 = true := rfl

private def sl208 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21937 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23908 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 4166 3 1 0 0 [6,9,8,7,3,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 2 0 0 [2,3,5])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21935 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 6 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 23437 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 4300 3 1 0 0 [6,8,3,2,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 2 0 0 [2,3,5])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl208_ok : checkNarSlice certNarTbl 21023 sl208 = true := rfl

private def sl209 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21936 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23857 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 4342 3 1 0 0 [6,9,8,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 2 0 0 [2,3,5])) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 472 1 2 0 0 [4,3,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21940 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 19423 2 3 0 1 [6,5,9,7,8,1,3,4,2])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10701 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 8101 2 0 1 0 [9,6,5,7,1,8,3,2,4])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (SB (SW 471 1 3 0 0 [3,4,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,4,7])) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl209_ok : checkNarSlice certNarTbl 21025 sl209 = true := rfl

private def sl210 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21938 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 23548 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 8097 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 2 0 0 [2,3,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21939 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 19245 3 1 2 0 [8,9,7,4,3,2,6,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 472 1 3 0 0 [3,4,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 2 0 0 [2,3,5])) (DF 0)) (DF 4) (SB (SW 472 1 2 0 0 [4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl210_ok : checkNarSlice certNarTbl 21027 sl210 = true := rfl

private def sl211 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21943 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23902 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 3 2 0 0 [7,9,4])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 1) (SB (SW 10382 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21941 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 6 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 23440 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 792 3 2 0 0 [7,9,6,4])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 1) (SB (SW 10405 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl211_ok : checkNarSlice certNarTbl 21029 sl211 = true := rfl

private def sl212 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21942 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23825 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 2 0 0 [0,1,5,4])) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 712 1 2 0 0 [8,9,5,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 5542 1 3 0 0 [5,3,2,6,8,9,4,1])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21946 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 19251 2 1 3 0 [5,6,4,3,2,9,8,7,1])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 10708 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 8142 1 0 2 0 [8,3,2,7,1,9,5,4,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 471 1 3 0 0 [2,3,7])) (DF 0)) (DF 1) (SB (SW 711 1 3 0 0 [5,6,8,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl212_ok : checkNarSlice certNarTbl 21031 sl212 = true := rfl

private def sl213 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21944 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 23551 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 712 1 2 0 0 [0,1,5,4])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 1) (SB (SW 7912 1 0 3 0 [5,2,3,4,1,6,8,7,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21945 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 19247 3 1 2 0 [8,9,7,3,2,6,5,0,1])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 1) (SB (SW 472 1 3 0 0 [2,3,7])) (DF 0)) (DF 3) (SB (SW 712 1 2 0 0 [8,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 712 1 3 0 0 [5,6,8,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl213_ok : checkNarSlice certNarTbl 21033 sl213 = true := rfl

private def sl214 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DG 7 1) (DN (SW 22471 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 5 1) (DN (SW 22008 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8981 1 0 2 0 [8,5,3,4,2,1,9,6,7]))) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11161 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DF 0) (DF 0) (SB (SW 447 2 0 0 0 [4,6,0])) (DF 0) (DF 0) (DF 0) (SB (SW 9033 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 4540 2 3 1 0 [1,6,7,2,9,4,3])) (DF 1) (DF 0))
]
private theorem sl214_ok : checkNarSlice certNarTbl 21035 sl214 = true := rfl

private def sl215 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 22477 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (BS 3 (BP 3 (DG 6 1) (DN (SW 22033 3 1 2 0 [8,9,7,4,3,6,5,2,0,1]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8762 1 0 3 0 [5,4,3,1,2,6,8,7,9]))) (DF 0) (DF 0) (SB (SW 506 0 2 0 0 [0,1,5])) (DF 0) (DF 0) (DF 0) (SB (SW 9037 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8798 1 0 2 0 [8,3,4,7,2,1,9,5,6]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 4873 3 1 2 0 [2,8,9,0,3,4,1,5])) (DF 1) (DF 0))
]
private theorem sl215_ok : checkNarSlice certNarTbl 21036 sl215 = true := rfl

private def sl216 : List NarTree := [
  (FR 2 (FR 1 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DG 7 1) (DN (SW 22480 2 3 1 0 [7,6,5,9,8,3,4,1,2,0]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22033 2 3 1 0 [7,6,5,9,8,3,4,1,2,0]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1090 2 1 0 0 [1,5,6,0,3]))) (DL 2))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8986 1 2 0 0 [9,4,3,7,5,8,0,1,2]))) (DF 0) (DF 0) (SB (SW 447 2 0 0 0 [3,5,0])) (DF 0) (DF 0) (DF 0) (SB (SW 4546 2 0 3 0 [3,5,0,2,4,8,9])) (DF 0)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11116 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])))
]
private theorem sl216_ok : checkNarSlice certNarTbl 21037 sl216 = true := rfl

private def sl217 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22487 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (BS 3 (BP 3 (DN (SW 22008 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 8981 1 0 2 0 [8,5,3,4,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9002 0 1 3 0 [6,1,0,2,3,4,7,8,9]))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 6089 0 2 3 0 [3,0,1,2,4,6,5,8])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1539 1 3 0 0 [0,0,3,5,2,8])) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22471 2 3 1 0 [7,6,9,8,4,5,3,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (BS 3 (BP 3 (DN (SW 22008 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 11161 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8983 1 0 3 0 [6,4,3,5,1,2,7,8,9]))) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 6090 0 2 3 0 [3,0,1,2,4,6,5,8])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1256 3 2 0 0 [2,2,8,9,1,7])) (DF 1) (DF 0))
]
private theorem sl217_ok : checkNarSlice certNarTbl 21038 sl217 = true := rfl

private def sl218 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22481 2 3 1 0 [6,5,9,8,7,4,3,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (BS 3 (BP 3 (DN (SW 22033 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8763 1 0 3 0 [5,4,3,1,2,6,8,7,9]))) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (SB (SW 9043 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0)) (DF 2) (DF 2) (SB (SW 8798 1 0 2 0 [8,3,4,7,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1256 3 2 0 0 [2,2,7,9,1,6])) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22477 2 3 1 0 [7,6,5,9,8,4,3,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (BS 3 (BP 3 (DN (SW 22033 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 8762 1 0 2 0 [8,4,3,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 9047 0 2 3 0 [3,0,1,2,5,6,4,9,8])) (DF 0)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8799 1 0 3 0 [6,3,4,5,1,2,7,8,9]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1539 1 3 0 0 [0,0,3,4,2,8])) (DF 1) (DF 0))
]
private theorem sl218_ok : checkNarSlice certNarTbl 21040 sl218 = true := rfl

private def sl219 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 9 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22166 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 22033 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 1090 2 1 0 0 [1,5,6,0,3])) (DR 2)) (DL 2))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8987 1 3 0 0 [6,3,4,9,7,5,0,2,1]))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 4547 2 0 3 0 [3,5,0,2,4,7,8])) (DF 0)) (DF 2) (DF 2) (SB (SW 11116 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl219_ok : checkNarSlice certNarTbl 21042 sl219 = true := rfl

private def sl220 : List NarTree := [
  (FR 2 (FR 1 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22480 2 3 1 0 [7,6,5,9,8,3,4,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 22033 2 3 1 0 [7,6,5,9,8,3,4,1,2,0])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 1090 2 1 0 0 [1,5,6,0,3])) (DR 2)) (DL 2))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 2) (DF 2) (SB (SW 8986 1 2 0 0 [9,4,3,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 4547 2 0 3 0 [3,5,0,2,4,8,9])) (DF 0)) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11122 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])))
]
private theorem sl220_ok : checkNarSlice certNarTbl 21043 sl220 = true := rfl

private def sl221 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20459 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0)) (BS 3 (BP 3 (DN (SW 23473 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (BP 3 (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 22165 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 7 0)) (BP 3 (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 7 0)))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DN (SW 1091 1 2 0 0 [0,2,3,1,5])) (DG 7 0)))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 1) (DF 1) (SB (SW 999 3 0 0 0 [6,6,9,7,5])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11082 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DF 4) (DF 7) (DF 4) (DF 4) (DF 7) (DF 4) (SB (SW 8980 1 0 2 0 [8,4,2,3,7,1,9,5,6])) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 11100 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0))
]
private theorem sl221_ok : checkNarSlice certNarTbl 21044 sl221 = true := rfl

private def sl222 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21994 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 23478 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22178 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 7 0)))) (DG 1 0)) (DG 0 1)))))) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8135 1 2 0 0 [8,4,3,2,9,6,5,7,1])) (DG 6 0)) (DG 1 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (DF 1) (SB (SW 757 0 3 0 0 [5,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10999 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 7) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 10671 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0))
]
private theorem sl222_ok : checkNarSlice certNarTbl 21045 sl222 = true := rfl

private def sl223 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 4 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1091 1 2 0 0 [0,2,3,1,5]))) (DG 4 0))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11163 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DF 7) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 8980 1 0 2 0 [8,4,2,3,7,1,9,5,6]))) (DF 0) (DF 0) (SB (SW 447 2 0 0 0 [3,5,0])) (DF 0) (DF 0) (DF 0) (SB (SW 9053 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0))
]
private theorem sl223_ok : checkNarSlice certNarTbl 21046 sl223 = true := rfl

private def sl224 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 7 0)) (DG 4 0))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 1091 1 2 0 0 [0,2,3,1,5])) (DG 7 0)) (DG 4 0))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11164 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DF 4) (DF 4) (SB (SW 8980 1 0 2 0 [8,4,2,3,7,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 9052 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0))
]
private theorem sl224_ok : checkNarSlice certNarTbl 21047 sl224 = true := rfl

private def sl225 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20069 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0)) (BS 3 (BP 3 (DN (SW 23470 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1)) (BP 3 (DN (SW 22163 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1)))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DN (SW 22479 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 7 0)) (BP 3 (DN (SW 22179 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 7 0)))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DN (SW 1091 2 1 0 0 [1,4,5,0,2])) (DG 7 0)))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11101 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 8760 1 0 2 0 [8,3,2,7,1,9,5,4,6])) (DF 3)) (DF 1) (DF 1) (SB (SW 714 3 1 0 0 [6,9,8,5])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11079 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])))
]
private theorem sl225_ok : checkNarSlice certNarTbl 21048 sl225 = true := rfl

private def sl226 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20464 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1))) (BS 3 (DG 3 0) (BP 3 (DN (SW 23496 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1)))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (BS 3 (DG 3 0) (BP 3 (DN (SW 22178 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 7 0)))) (DG 1 0)) (DG 0 1)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5706 1 0 2 0 [8,3,2,7,1,9,5,6])) (DG 6 0)) (DG 1 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 4312 0 2 3 0 [2,1,4,5,3,7,9])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 7) (DF 1) (DF 0)) (DF 1) (DF 1) (SB (SW 757 0 3 0 0 [4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10996 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])))
]
private theorem sl226_ok : checkNarSlice certNarTbl 21049 sl226 = true := rfl

private def sl227 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 3 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 22163 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 3 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DG 3 1) (DN (SW 22179 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DG 3 1) (DN (SW 1091 2 1 0 0 [1,4,5,0,2]))) (DG 3 0))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 0) (DF 0) (SB (SW 447 3 0 0 0 [3,7,0])) (DF 0) (DF 0) (DF 0) (SB (SW 11175 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0)) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 8760 1 0 2 0 [8,3,2,7,1,9,5,4,6]))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8995 1 0 3 0 [5,2,3,4,0,1,6,7,9])))
]
private theorem sl227_ok : checkNarSlice certNarTbl 21050 sl227 = true := rfl

private def sl228 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 3 0)) (BS 3 (BP 3 (DN (SW 22163 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DN (SW 22179 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 7 0)) (DG 3 0))) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (BS 3 (BP 3 (DN (SW 1091 2 1 0 0 [1,4,5,0,2])) (DG 7 0)) (DG 3 0))) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11174 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0)) (DF 3) (DF 3) (SB (SW 8760 1 0 2 0 [8,3,2,7,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 8996 1 0 3 0 [5,2,3,4,0,1,6,7,9]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22152 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22008 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 8983 1 0 2 0 [8,5,3,4,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (SB (SW 9002 0 1 3 0 [6,1,0,2,3,4,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 6095 0 2 3 0 [3,0,1,2,4,6,5,8])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1131 2 3 0 0 [1,6,7,2,9])) (DF 1) (DF 0))
]
private theorem sl228_ok : checkNarSlice certNarTbl 21051 sl228 = true := rfl

private def sl229 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22164 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22008 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (SB (SW 8763 1 0 3 0 [5,4,3,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (SB (SW 9057 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0)) (DF 2) (DF 2) (SB (SW 8799 1 0 2 0 [8,3,4,7,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1131 3 2 0 0 [2,7,9,1,6])) (DF 1) (DF 0)),
  (FR 2 (FR 1 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22166 2 3 1 0 [7,6,5,9,8,3,4,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22008 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1090 2 1 0 0 [1,5,6,0,3])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 2) (DF 2) (SB (SW 8987 1 2 0 0 [9,4,3,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 4567 2 0 3 0 [3,5,0,2,4,8,9])) (DF 0)) (DF 1) (DF 1) (SB (SW 11122 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl229_ok : checkNarSlice certNarTbl 21053 sl229 = true := rfl

private def sl230 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23473 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (BP 3 (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22165 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 7 0)) (BP 3 (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DN (SW 1091 1 2 0 0 [0,2,3,1,5])) (DG 7 0))) (DR 1)) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 1) (DF 1) (SB (SW 11082 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 7) (DF 4) (SB (SW 8982 1 0 2 0 [8,4,2,3,7,1,9,5,6])) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11102 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23478 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22178 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (SB (SW 10999 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 7) (DF 1) (DF 0)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 10673 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0))
]
private theorem sl230_ok : checkNarSlice certNarTbl 21055 sl230 = true := rfl

private def sl231 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 1091 1 2 0 0 [0,2,3,1,5]))) (DG 4 0)) (DR 1)) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 1) (DF 1) (SB (SW 11163 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 8982 1 0 2 0 [8,4,2,3,7,1,9,5,6]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 9060 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0))
]
private theorem sl231_ok : checkNarSlice certNarTbl 21057 sl231 = true := rfl

private def sl232 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22150 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22179 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 1 2 0 0 [0,2,3,1,5])) (DG 7 0)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 1) (DF 1) (SB (SW 11164 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (SB (SW 8982 1 0 2 0 [8,4,2,3,7,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 9059 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0))
]
private theorem sl232_ok : checkNarSlice certNarTbl 21058 sl232 = true := rfl

private def sl233 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23470 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1)) (BP 3 (DN (SW 22163 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22165 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 7 0)) (BP 3 (DN (SW 22179 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DN (SW 1091 2 1 0 0 [1,4,5,0,2])) (DG 7 0))) (DR 1)) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11103 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 8761 1 0 2 0 [8,3,2,7,1,9,5,4,6])) (DF 3)) (DF 1) (DF 1) (SB (SW 11079 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23496 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22178 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 4314 0 2 3 0 [2,1,4,5,3,7,9])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 7) (DF 1) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 1) (SB (SW 10996 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl233_ok : checkNarSlice certNarTbl 21059 sl233 = true := rfl

private def sl234 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 22163 3 2 1 0 [9,8,7,6,5,4,3,2,1,0]))) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22179 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 1091 2 1 0 0 [1,4,5,0,2]))) (DG 3 0)) (DR 1)) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (SB (SW 11179 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0)) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 8761 1 0 2 0 [8,3,2,7,1,9,5,4,6]))) (DF 1) (DF 1) (SB (SW 8995 1 0 3 0 [5,2,3,4,0,1,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl234_ok : checkNarSlice certNarTbl 21061 sl234 = true := rfl

private def sl235 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22163 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22179 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 7 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 2 1 0 0 [1,4,5,0,2])) (DG 7 0)) (DG 3 0)) (DR 1)) (DL 1)) (DR 0))))) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (SB (SW 11178 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0)) (DF 3) (DF 3) (SB (SW 8761 1 0 2 0 [8,3,2,7,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 1) (DF 1) (SB (SW 8996 1 0 3 0 [5,2,3,4,0,1,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22554 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 6 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl235_ok : checkNarSlice certNarTbl 21062 sl235 = true := rfl

private def sl236 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22564 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 1 0)) (DG 0 1)))))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 5691 1 2 0 0 [8,4,3,2,9,5,7,1]))) (DG 1 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22303 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 6 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl236_ok : checkNarSlice certNarTbl 21064 sl236 = true := rfl

private def sl237 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 22397 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 5 0)) (DG 1 0)) (DG 0 1)))))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 845 2 1 0 0 [9,9,5,8,3]))) (DG 1 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23092 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 4 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2552 1 3 0 0 [3,4,2,9,1])) (DG 4 1)) (DL 6)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl237_ok : checkNarSlice certNarTbl 21066 sl237 = true := rfl

private def sl238 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17209 3 2 1 0 [9,8,7,6,5,4,2,1,0])) (DG 3 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DL 5))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 344 1 3 0 0 [5,3,6])) (DG 3 1)) (DL 6)) (DG 0 1)) (DL 5)))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3))
]
private theorem sl238_ok : checkNarSlice certNarTbl 21068 sl238 = true := rfl

private def st_21069 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [0,3,0] [[],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[]] [] [] 7 7),(NF [2,3,2] [[0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0],[0]] [] [] 7 7)]
private def d7 : NarDesubTree := (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20056 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0))
private theorem d7_ok : checkNarDesubTree certNarTbl st_21069 15 ((A0.setS 0 0).setP 0 0) d7 = true := rfl
private def d8 : NarDesubTree := (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23468 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 5 1)) (BP 3 (DN (SW 22474 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 5 1))) (DG 4 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22473 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (BP 3 (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1))) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 22032 0 3 2 1 [2,1,0,9,8,6,7,3,5,4])) (DG 5 1))) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22153 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (BP 3 (DN (SW 22026 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 22006 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 22026 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22006 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 22001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 7 0) (BP 3 (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DN (SW 22107 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DN (SW 22108 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])))) (BS 3 (DG 5 0) (BP 3 (DN (SW 22110 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DN (SW 23489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))))
private theorem d8_ok : checkNarDesubTree certNarTbl st_21069 15 ((A0.setS 0 0).setP 0 1) d8 = true := rfl
private def d6 : NarDesubTree := BP 0 d7 d8
private theorem d6_ok : checkNarDesubTree certNarTbl st_21069 15 (A0.setS 0 0) d6 = true := checkNarDesubTree_branchP_of rfl d7_ok d8_ok
private def d9 : NarDesubTree := (DL 0)
private theorem d9_ok : checkNarDesubTree certNarTbl st_21069 15 (A0.setS 0 1) d9 = true := rfl
private def d5 : NarDesubTree := BS 0 d6 d9
private theorem d5_ok : checkNarDesubTree certNarTbl st_21069 15 A0 d5 = true := checkNarDesubTree_branchS_of rfl d6_ok d9_ok
private def t4 : NarTree := D d5
private theorem t4_ok : checkNarTree certNarTbl st_21069 15 t4 = true := checkNarTree_desub_of d5_ok
private def t3 : NarTree := FR 3 t4 (DF 5) (SB (SW 10778 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1091 1 2 0 0 [8,5,4,9,7])) (DG 7 0))) (DG 5 0)))) (DL 0)))) (DF 2) (SB (SW 11085 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 5)
private theorem t3_ok : checkNarTree certNarTbl st_21069 7 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private def t2 : NarTree := FR 2 t3 (DF 4) (SB (SW 10784 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 4) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 1091 0 3 0 0 [6,1,2,7,9])) (DR 7))) (DG 4 0)))) (DL 0))) (DF 5) (DF 7) (DF 5) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 49 0 0 0 0 [6,2])) (DG 4 0)))) (DL 0)))) (DF 5))) (DF 1) (SB (SW 11094 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 4)
private theorem t2_ok : checkNarTree certNarTbl st_21069 3 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private def t1 : NarTree := FR 1 t2 (DF 4) (SB (SW 10780 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 4) (DF 0) (SB (SW 1862 3 2 0 0 [5,5,8,9,4,4,7])) (DF 0) (SB (SW 10949 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 4)
private theorem t1_ok : checkNarTree certNarTbl st_21069 1 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 0 t1 (SB (SW 10770 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (SB (SW 714 1 2 0 0 [0,3,4,1])) (DF 0) (SB (SW 614 1 2 0 0 [0,0,4,1])) (DF 0) (DF 0) (SB (SW 10948 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))
private theorem t0_ok : checkNarTree certNarTbl st_21069 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_21069_ok : ∃ st tr, certNarTbl.get 21069 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21069) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl239 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20073 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23471 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 5 1))) (DG 4 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22150 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DG 5 1))) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 5 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22163 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1))) (BS 3 (DG 2 0) (DG 7 0))) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22179 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DN (SW 22010 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])))) (BS 3 (DG 2 0) (DG 7 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 5 0)) (BS 3 (DG 2 0) (DG 5 0))))))) (DL 0))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1091 1 2 0 0 [8,5,4,9,7])) (DG 7 0))) (DG 5 0)))) (DL 0)))) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4335 1 0 2 0 [8,5,3,4,0,2,9])) (DG 4 1)) (DG 1 0)) (DG 5 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 4) (DF 7) (DF 4) (DF 1) (DF 7) (DF 1) (SB (SW 11013 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 4)) (DF 4) (DF 5) (DF 4) (DF 0) (DF 5) (DF 0) (SB (SW 8872 3 2 0 0 [5,8,9,4,7,6,3,2,0])) (DF 4)) (DF 2) (DF 0) (SB (SW 714 1 2 0 0 [0,3,4,1])) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 11055 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])))
]
private theorem sl239_ok : checkNarSlice certNarTbl 21070 sl239 = true := rfl

private def sl240 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20069 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23470 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 5 1))) (DG 4 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22479 0 2 1 3 [1,0,2,6,7,3,4,5,8,9])) (DG 5 1))) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 5 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22163 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 7 1))) (BS 3 (DG 2 0) (DG 7 0))) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22179 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DN (SW 22010 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 2 0) (DG 7 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 5 0)) (BS 3 (DG 2 0) (DG 5 0))))))) (DL 0))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (DG 0 0)) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1091 0 2 0 0 [8,2,1,9,7])) (DG 7 0))) (DG 5 0)))) (DL 0)))) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3182 2 0 1 0 [9,8,2,0,4,5])) (DG 4 1)) (DG 1 0)) (DG 5 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 4) (DF 7) (DF 4) (DF 1) (DF 7) (DF 1) (SB (SW 11040 3 0 1 0 [7,9,8,2,1,0,6,5,3,4])) (DF 4)) (DF 4) (DF 5) (DF 4) (DF 0) (DF 5) (DF 0) (SB (SW 8764 2 3 0 0 [4,6,7,5,8,3,1,2,0])) (DF 4)) (DF 2) (DF 0) (SB (SW 714 1 2 0 0 [0,3,4,1])) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 11008 3 2 1 0 [2,8,9,1,7,6,0,5,4,3])))
]
private theorem sl240_ok : checkNarSlice certNarTbl 21071 sl240 = true := rfl

private def sl241 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 20075 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23475 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 6 1))) (DG 4 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22480 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])) (DG 8 0))) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 8 1)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22164 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (BS 3 (DG 2 0) (DG 6 0))) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22008 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22034 0 2 1 3 [1,0,2,5,6,3,4,7,9,8])))) (BS 3 (DG 2 0) (DG 6 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 8 1)) (BS 3 (DG 2 0) (DG 6 0))))))) (DL 0))) (DF 2) (SB (SW 1862 2 1 0 0 [9,9,6,5,8,8,4])) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3182 1 0 2 0 [8,7,2,1,5,6])) (DG 4 1)) (DG 1 0)) (DR 8)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 4) (DF 6) (DF 4) (DF 1) (DF 6) (DF 1) (SB (SW 8869 3 1 0 0 [6,9,8,7,5,4,3,2,1])) (DF 4)) (DF 4) (DF 8) (DF 4) (DF 0) (DF 8) (DF 0) (SB (SW 8766 2 3 0 0 [4,5,6,8,7,3,1,2,0])) (DF 4)) (DF 2) (DF 0) (SB (SW 714 1 2 0 0 [0,3,4,1])) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 10994 3 2 1 0 [2,7,9,8,1,6,5,0,4,3])))
]
private theorem sl241_ok : checkNarSlice certNarTbl 21072 sl241 = true := rfl

private def st_21073 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[]] [] [] 7 7),(NF [2,3,2] [[0,1],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0],[0,1]] [] [] 2 7)]
private def t14 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22474 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 22032 0 3 2 1 [2,1,0,9,8,6,7,3,5,4])) (DG 5 1)) (DG 2 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22006 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1)) (DG 2 0))) (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 22001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DN (SW 22107 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DN (SW 22108 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22110 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DN (SW 23489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))))) (DL 0)))
private theorem t14_ok : checkNarTree certNarTbl st_21073 15 t14 = true := rfl
private def t13 : NarTree := FR 3 t14 (DF 2) (DF 2) (SB (SW 11085 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10938 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 10944 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))) (BS 2 (DG 4 0) (BP 2 (DN (SW 10951 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 11201 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))))))) (DL 0))))
private theorem t13_ok : checkNarTree certNarTbl st_21073 7 t13 = true := checkNarTree_freeze_fast_of rfl t14_ok rfl
private def t12 : NarTree := FR 2 t13 (DF 4) (SB (SW 11206 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 4) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DN (SW 1091 0 3 0 0 [6,1,2,7,9])) (DR 7)) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 49 0 0 0 0 [6,2])) (DG 4 0)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7))) (DF 1) (SB (SW 11229 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 4)
private theorem t12_ok : checkNarTree certNarTbl st_21073 3 t12 = true := checkNarTree_freeze_fast_of rfl t13_ok rfl
private def t11 : NarTree := FR 1 t12 (DF 4) (SB (SW 10919 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 4) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 1090 0 2 0 0 [3,0,1,4,6])) (DR 5)) (DG 2 0)) (DR 4)))) (DL 0))) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 159 3 0 0 0 [4,6,8])) (DF 4))) (DF 0) (SB (SW 11132 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 4)
private theorem t11_ok : checkNarTree certNarTbl st_21073 1 t11 = true := checkNarTree_freeze_fast_of rfl t12_ok rfl
private def t10 : NarTree := FR 0 t11 (SB (SW 11138 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 10965 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))
private theorem t10_ok : checkNarTree certNarTbl st_21073 0 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private theorem st_21073_ok : ∃ st tr, certNarTbl.get 21073 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21073) (tr := t10) rfl (checkNarRoot_of rfl t10_ok)

private def st_21074 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0,1],[0]] [] [] 7 7),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,2,3] [[0],[0,1]] [] [] 2 7)]
private def t19 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22473 0 3 2 1 [2,1,0,8,9,7,6,3,5,4])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22027 0 3 2 1 [2,1,0,8,9,7,6,3,5,4])) (DG 5 1)) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 22032 0 2 3 1 [1,2,0,7,6,8,9,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22006 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 7 1)) (DG 2 0))) (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22001 1 0 2 3 [3,4,5,0,1,2,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 22107 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 22002 0 3 2 1 [2,1,0,8,9,7,6,3,5,4])) (DN (SW 22110 0 2 1 3 [1,0,2,6,7,3,4,5,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22108 0 3 2 1 [2,1,0,8,9,7,6,3,5,4])) (DN (SW 23489 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))))))) (DL 0)))
private theorem t19_ok : checkNarTree certNarTbl st_21074 15 t19 = true := rfl
private def t18 : NarTree := FR 3 t19 (DF 2) (DF 2) (SB (SW 11094 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10938 0 2 1 0 [8,2,1,0,9,7,6,3,4,5])) (DN (SW 10944 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])))) (BS 2 (DG 4 0) (BP 2 (DN (SW 10943 0 2 1 0 [8,2,1,0,9,7,6,3,4,5])) (DN (SW 10956 0 2 1 0 [8,2,1,0,9,7,6,3,4,5]))))))) (DL 0))))
private theorem t18_ok : checkNarTree certNarTbl st_21074 7 t18 = true := checkNarTree_freeze_fast_of rfl t19_ok rfl
private def t17 : NarTree := FR 2 t18 (DF 4) (SB (SW 10793 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 4) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 1091 1 3 0 0 [6,4,5,7,9])) (DR 7)) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 6) (BP 1 (DN (SW 49 1 0 0 0 [6,5])) (DG 4 0)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7))) (DF 1) (SB (SW 11115 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 4)
private theorem t17_ok : checkNarTree certNarTbl st_21074 3 t17 = true := checkNarTree_freeze_fast_of rfl t18_ok rfl
private def t16 : NarTree := FR 1 t17 (DF 4) (SB (SW 10803 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 4) (DF 0) (SB (SW 1539 2 3 0 0 [4,4,6,7,5,9])) (DF 0) (SB (SW 10968 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 4)
private theorem t16_ok : checkNarTree certNarTbl st_21074 1 t16 = true := checkNarTree_freeze_fast_of rfl t17_ok rfl
private def t15 : NarTree := FR 0 t16 (SB (SW 11137 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 11087 1 2 3 0 [0,3,4,5,1,6,7,2,9,8]))
private theorem t15_ok : checkNarTree certNarTbl st_21074 0 t15 = true := checkNarTree_freeze_fast_of rfl t16_ok rfl
private theorem st_21074_ok : ∃ st tr, certNarTbl.get 21074 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21074) (tr := t15) rfl (checkNarRoot_of rfl t15_ok)

private def st_21075 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0,1],[0]] [] [] 7 7),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0],[0,1]] [] [] 2 5)]
private def t23 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22153 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 6 1)) (DG 2 0)) (DG 4 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22026 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 22006 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 6 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22006 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 6 1)) (DG 2 0))) (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 3 2 1 [2,1,0,7,9,8,6,5,3,4])) (DN (SW 22005 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DN (SW 22108 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 22001 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DN (SW 22110 0 2 3 1 [1,2,0,6,5,7,9,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22107 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DN (SW 23489 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))))))) (DL 0))) (DF 4) (SB (SW 10799 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DN (SW 1091 3 1 0 0 [6,9,8,5,4])) (DR 6)) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (SB (SW 11118 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 4))
private theorem t23_ok : checkNarTree certNarTbl st_21075 11 t23 = true := rfl
private def t22 : NarTree := FR 1 t23 (DF 4) (SB (SW 10806 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 1091 0 2 0 0 [3,0,1,4,5])) (DG 8 0)) (DG 2 0)) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 3 (BP 3 (DN (SW 49 0 0 0 0 [3,1])) (DG 6 0)) (DG 2 0))) (DL 0)))) (DF 4))) (DF 0) (SB (SW 11125 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4)
private theorem t22_ok : checkNarTree certNarTbl st_21075 9 t22 = true := checkNarTree_freeze_fast_of rfl t23_ok rfl
private def t21 : NarTree := FR 3 t22 (DF 2) (DF 2) (SB (SW 10949 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10936 0 2 1 0 [7,2,1,0,9,6,5,8,3,4])) (DN (SW 10942 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])))) (BS 2 (DG 4 0) (BP 2 (DN (SW 10937 0 2 1 0 [7,2,1,0,9,6,5,8,3,4])) (DN (SW 10955 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))))))) (DL 0))) (DF 4) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (DN (SW 172 1 0 0 0 [5,7,4])) (DN (SW 170 1 0 0 0 [5,7,4]))))) (DL 0)))) (DF 4) (DF 1) (DF 6) (DF 1) (DF 9) (DF 4)) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (DL 4) (BP 2 (DN (SW 172 0 0 0 0 [3,7,0])) (DN (SW 51 2 0 0 0 [4,6]))))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 5) (DF 4))) (DF 4) (DF 0) (DF 8) (DF 0) (DF 8) (DF 4)))
private theorem t21_ok : checkNarTree certNarTbl st_21075 1 t21 = true := checkNarTree_freeze_fast_of rfl t22_ok rfl
private def t20 : NarTree := FR 0 t21 (SB (SW 10781 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 10950 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem t20_ok : checkNarTree certNarTbl st_21075 0 t20 = true := checkNarTree_freeze_fast_of rfl t21_ok rfl
private theorem st_21075_ok : ∃ st tr, certNarTbl.get 21075 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21075) (tr := t20) rfl (checkNarRoot_of rfl t20_ok)

private def st_21076 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[]] [] [] 7 7),(NF [2,0,2] [[0,1],[]] [] [] 7 7),(NF [2,3,2] [[0,1],[]] [] [] 7 7),(NF [3,1,3] [[],[0,1]] [] [] 2 7),(NF [3,2,3] [[],[0,1]] [] [] 2 7)]
private def t27 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22474 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0)) (DG 4 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22032 0 3 2 1 [2,1,0,9,8,6,7,3,5,4]))) (DG 2 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22110 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0))))))) (DL 0))) (DF 4) (SB (SW 11224 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 3 0 0 [6,1,2,7,9]))) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (SB (SW 11230 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 4))
private theorem t27_ok : checkNarTree certNarTbl st_21076 11 t27 = true := rfl
private def t26 : NarTree := FR 1 t27 (DF 4) (SB (SW 10811 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 4) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,0,1,4,6]))) (DG 2 0)) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 105 0 0 0 0 [3,5,1])) (DF 4))) (DF 0) (SB (SW 11131 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 4)
private theorem t26_ok : checkNarTree certNarTbl st_21076 9 t26 = true := checkNarTree_freeze_fast_of rfl t27_ok rfl
private def t25 : NarTree := FR 3 t26 (SB (SW 10778 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11085 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))
private theorem t25_ok : checkNarTree certNarTbl st_21076 1 t25 = true := checkNarTree_freeze_fast_of rfl t26_ok rfl
private def t24 : NarTree := FR 0 t25 (SB (SW 10794 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 10961 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))
private theorem t24_ok : checkNarTree certNarTbl st_21076 0 t24 = true := checkNarTree_freeze_fast_of rfl t25_ok rfl
private theorem st_21076_ok : ∃ st tr, certNarTbl.get 21076 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21076) (tr := t24) rfl (checkNarRoot_of rfl t24_ok)

private def st_21077 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0,1],[]] [] [] 7 7),(NF [3,0,3] [[1],[1]] [] [] 2 7),(NF [3,2,3] [[],[0,1]] [] [] 2 7)]
private def t30 : NarTree := (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22473 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22032 0 2 3 1 [1,2,0,7,6,8,9,3,4,5]))) (DG 2 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22002 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22108 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0))))))) (DL 0))) (DF 4) (SB (SW 10791 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 1 3 0 0 [6,4,5,7,9]))) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (SB (SW 11111 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 4)) (SB (SW 10784 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11094 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])))
private theorem t30_ok : checkNarTree certNarTbl st_21077 3 t30 = true := rfl
private def t29 : NarTree := FR 1 t30 (DF 4) (SB (SW 10797 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 4) (DF 0) (SB (SW 4873 0 2 3 0 [3,1,2,4,6,7,5,9])) (DF 0) (SB (SW 10964 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 4)
private theorem t29_ok : checkNarTree certNarTbl st_21077 1 t29 = true := checkNarTree_freeze_fast_of rfl t30_ok rfl
private def t28 : NarTree := FR 0 t29 (SB (SW 10777 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 11084 1 2 3 0 [0,3,4,5,1,6,7,2,9,8]))
private theorem t28_ok : checkNarTree certNarTbl st_21077 0 t28 = true := checkNarTree_freeze_fast_of rfl t29_ok rfl
private theorem st_21077_ok : ∃ st tr, certNarTbl.get 21077 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21077) (tr := t28) rfl (checkNarRoot_of rfl t28_ok)

private def st_21078 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0,1],[]] [] [] 7 7),(NF [3,0,3] [[1],[1]] [] [] 2 7),(NF [3,1,3] [[],[0,1]] [] [] 2 7),(NF [3,2,3] [[],[0,1]] [] [] 2 7)]
private def t34 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22153 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)) (DG 4 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (DG 4 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 3 2 1 [2,1,0,7,9,8,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22107 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))))))) (DL 0))) (DF 4) (SB (SW 10800 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 3 1 0 0 [6,9,8,5,4]))) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (SB (SW 11119 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 4))
private theorem t34_ok : checkNarTree certNarTbl st_21078 11 t34 = true := rfl
private def t33 : NarTree := FR 1 t34 (DF 4) (SB (SW 10800 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 2 0 0 [3,0,1,4,5]))) (DG 2 0)) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 3 (BP 3 (DG 2 1) (DN (SW 49 0 0 0 0 [3,1]))) (DG 2 0))) (DL 0)))) (DF 4))) (DF 0) (SB (SW 11119 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4)
private theorem t33_ok : checkNarTree certNarTbl st_21078 9 t33 = true := checkNarTree_freeze_fast_of rfl t34_ok rfl
private def t32 : NarTree := FR 3 t33 (SB (SW 10780 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10949 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))
private theorem t32_ok : checkNarTree certNarTbl st_21078 1 t32 = true := checkNarTree_freeze_fast_of rfl t33_ok rfl
private def t31 : NarTree := FR 0 t32 (SB (SW 10780 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 10949 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem t31_ok : checkNarTree certNarTbl st_21078 0 t31 = true := checkNarTree_freeze_fast_of rfl t32_ok rfl
private theorem st_21078_ok : ∃ st tr, certNarTbl.get 21078 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21078) (tr := t31) rfl (checkNarRoot_of rfl t31_ok)

private def st_21079 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[]] [] [] 7 7),(NF [2,3,2] [[0],[0]] [] [] 7 7),(NF [3,0,3] [[0,1],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0],[0]] [] [] 7 7)]
private def d42 : NarDesubTree := (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20110 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))
private theorem d42_ok : checkNarDesubTree certNarTbl st_21079 15 ((A0.setS 0 0).setP 0 0) d42 = true := rfl
private def d43 : NarDesubTree := (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23469 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1)) (BP 3 (DN (SW 22155 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1))) (DG 3 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22151 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)) (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22032 3 0 2 1 [7,9,8,1,0,6,5,4,2,3])) (DG 4 1))) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22154 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 6 1)) (BP 3 (DN (SW 22026 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 22006 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 22027 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22032 1 2 0 3 [3,2,4,5,6,0,1,8,9,7]))) (BP 3 (DN (SW 21999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22002 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 22001 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DN (SW 22108 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])))))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22002 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DN (SW 22111 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])))) (BS 3 (DG 4 0) (BP 3 (DN (SW 22110 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DN (SW 23491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))))
private theorem d43_ok : checkNarDesubTree certNarTbl st_21079 15 ((A0.setS 0 0).setP 0 1) d43 = true := rfl
private def d41 : NarDesubTree := BP 0 d42 d43
private theorem d41_ok : checkNarDesubTree certNarTbl st_21079 15 (A0.setS 0 0) d41 = true := checkNarDesubTree_branchP_of rfl d42_ok d43_ok
private def d44 : NarDesubTree := (DL 0)
private theorem d44_ok : checkNarDesubTree certNarTbl st_21079 15 (A0.setS 0 1) d44 = true := rfl
private def d40 : NarDesubTree := BS 0 d41 d44
private theorem d40_ok : checkNarDesubTree certNarTbl st_21079 15 A0 d40 = true := checkNarDesubTree_branchS_of rfl d41_ok d44_ok
private def t39 : NarTree := D d40
private theorem t39_ok : checkNarTree certNarTbl st_21079 15 t39 = true := checkNarTree_desub_of d40_ok
private def t38 : NarTree := FR 2 t39 (DF 3) (SB (SW 10910 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1091 3 0 0 0 [6,9,7,5,1])) (DR 6))) (DG 3 0)))) (DL 0)))) (DF 1) (SB (SW 11086 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 3)
private theorem t38_ok : checkNarTree certNarTbl st_21079 11 t38 = true := checkNarTree_freeze_fast_of rfl t39_ok rfl
private def t37 : NarTree := FR 3 t38 (DF 4) (SB (SW 10794 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1090 1 0 0 0 [8,4,2,7,0])) (DG 6 0))) (DG 4 0)))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 1) (DF 6) (DF 1) (SB (SW 105 0 0 0 0 [6,5,1])) (DF 3))) (DF 4) (SB (SW 10961 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4)
private theorem t37_ok : checkNarTree certNarTbl st_21079 3 t37 = true := checkNarTree_freeze_fast_of rfl t38_ok rfl
private def t36 : NarTree := FR 0 t37 (SB (SW 11136 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (SB (SW 714 1 2 0 0 [0,2,3,1])) (DF 0) (SB (SW 614 1 2 0 0 [0,0,3,1])) (DF 0) (DF 0) (SB (SW 11076 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))
private theorem t36_ok : checkNarTree certNarTbl st_21079 2 t36 = true := checkNarTree_freeze_fast_of rfl t37_ok rfl
private def t35 : NarTree := FR 1 t36 (DF 3) (SB (SW 10777 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 3) (DF 0) (SB (SW 1862 3 2 0 0 [4,4,8,9,3,3,6])) (DF 0) (SB (SW 11084 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 3)
private theorem t35_ok : checkNarTree certNarTbl st_21079 0 t35 = true := checkNarTree_freeze_fast_of rfl t36_ok rfl
private theorem st_21079_ok : ∃ st tr, certNarTbl.get 21079 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21079) (tr := t35) rfl (checkNarRoot_of rfl t35_ok)

private def st_21080 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[]] [] [] 7 7),(NF [2,3,2] [[0,1],[0]] [] [] 7 7),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0],[0,1]] [] [] 2 5)]
private def t48 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22155 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1)) (DG 4 0)) (DG 3 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1)) (DG 4 0)) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 22032 3 0 2 1 [7,9,8,1,0,6,5,4,2,3])) (DG 4 1)) (DG 4 0)) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22006 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1)) (DG 4 0))) (BP 2 (BS 3 (BP 3 (DN (SW 21999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22005 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22001 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DN (SW 22108 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0)))) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 22002 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DN (SW 22111 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22110 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DN (SW 23491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))))) (DL 0))) (DF 3) (SB (SW 11205 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 3 (BP 3 (DN (SW 1091 3 0 0 0 [6,9,7,5,1])) (DR 6)) (DG 4 0)) (DG 3 0)))) (DL 0)))) (DF 1) (SB (SW 11231 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 3))
private theorem t48_ok : checkNarTree certNarTbl st_21080 11 t48 = true := rfl
private def t47 : NarTree := FR 3 t48 (DF 4) (DF 4) (SB (SW 10961 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10936 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DN (SW 10942 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 10946 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DN (SW 10972 0 1 2 0 [7,0,1,8,2,4,3,9,5,6]))))))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 7) (BP 1 (DN (SW 172 0 0 0 0 [5,6,1])) (DN (SW 172 0 0 0 0 [5,6,1]))))) (DL 0)))) (DF 3) (DF 1) (DF 6) (DF 1) (DF 9) (DF 3)))
private theorem t47_ok : checkNarTree certNarTbl st_21080 3 t47 = true := checkNarTree_freeze_fast_of rfl t48_ok rfl
private def t46 : NarTree := FR 1 t47 (DF 3) (SB (SW 10812 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])) (DF 3) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 1 0)) (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 1090 0 2 0 0 [2,0,1,3,5])) (DR 4)) (DL 4)) (DR 3)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 159 3 0 0 0 [3,5,8])) (DF 3)) (DF 4) (DF 4) (SB (SW 201 2 0 0 0 [3,3,7,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (SB (SW 11133 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])) (DF 3)
private theorem t46_ok : checkNarTree certNarTbl st_21080 1 t46 = true := checkNarTree_freeze_fast_of rfl t47_ok rfl
private def t45 : NarTree := FR 0 t46 (SB (SW 11139 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 11088 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))
private theorem t45_ok : checkNarTree certNarTbl st_21080 0 t45 = true := checkNarTree_freeze_fast_of rfl t46_ok rfl
private theorem st_21080_ok : ∃ st tr, certNarTbl.get 21080 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21080) (tr := t45) rfl (checkNarRoot_of rfl t45_ok)

private def sl242 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20111 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23472 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))) (DG 3 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22471 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (DG 4 0)) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22164 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 6 1))) (BS 3 (DG 4 0) (DG 6 0))) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22008 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22034 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])))) (BS 3 (DG 4 0) (DG 6 0)))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (DG 4 0)) (BS 3 (DG 4 0) (DG 4 0))))))) (DL 0))) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1090 1 0 0 0 [8,4,2,7,0])) (DG 6 0))) (DG 4 0)))) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8133 1 0 2 0 [8,4,2,3,7,0,9,5,6])) (DG 3 1)) (DG 1 0)) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5698 1 0 2 0 [8,4,2,3,7,0,9,5])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0)))) (DF 4)) (DF 3) (DF 6) (DF 3) (DF 1) (DF 6) (DF 1) (SB (SW 11005 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 3)) (DF 7) (DF 0) (SB (SW 714 1 2 0 0 [0,2,3,1])) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 11083 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (DF 3) (DF 4) (DF 3) (DF 0) (DF 4) (DF 0) (SB (SW 5987 2 3 0 0 [3,6,4,8,7,2,1,0])) (DF 3))
]
private theorem sl242_ok : checkNarSlice certNarTbl 21081 sl242 = true := rfl

private def sl243 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20073 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23471 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 5 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22150 0 2 1 3 [1,0,2,6,7,3,4,5,9,8])) (DG 5 1))))) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 5 0))))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22163 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22179 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DN (SW 22000 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])))))) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 5 0))))))) (DL 0))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 1091 1 2 0 0 [8,5,4,9,7])))) (DG 5 0)))) (DL 0)))) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 4335 1 0 2 0 [8,5,3,4,0,2,9]))) (DG 1 0)) (DG 5 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1) (DF 4)) (DF 5) (DF 5) (DF 5) (DF 0) (DF 5) (DF 0) (SB (SW 8867 3 2 0 0 [5,8,9,4,7,6,3,2,0])) (DF 5)) (DF 2) (DF 0) (SB (SW 988 2 3 0 0 [1,6,7,2,9])) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 11053 3 2 1 0 [2,9,8,1,7,6,0,5,4,3])))
]
private theorem sl243_ok : checkNarSlice certNarTbl 21082 sl243 = true := rfl

private def st_21083 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[1]] [] [] 2 7),(NF [0,3,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[]] [] [] 7 7),(NF [1,3,1] [[0,1],[0]] [] [] 7 5),(NF [2,0,2] [[1],[]] [] [] 7 7),(NF [2,3,2] [[1],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0,1]] [] [] 2 7),(NF [3,2,3] [[0],[1]] [] [] 2 7)]
private def t50 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22474 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 5 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22032 0 3 2 1 [2,1,0,9,8,6,7,3,5,4])) (DG 5 1)) (DG 2 0))))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22026 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 22001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DN (SW 22108 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))))))) (DL 0))) (DF 2) (DF 2) (SB (SW 11067 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 10938 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])))) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 10951 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))))) (DL 0))))) (SB (SW 10058 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 11206 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 4)) (DF 5) (SB (SW 10853 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 5) (DF 0) (SB (SW 1255 3 2 0 0 [5,5,8,9,4,7])) (DF 0) (SB (SW 10899 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 5))
private theorem t50_ok : checkNarTree certNarTbl st_21083 1 t50 = true := rfl
private def t49 : NarTree := FR 0 t50 (SB (SW 10761 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 10883 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))
private theorem t49_ok : checkNarTree certNarTbl st_21083 0 t49 = true := checkNarTree_freeze_fast_of rfl t50_ok rfl
private theorem st_21083_ok : ∃ st tr, certNarTbl.get 21083 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21083) (tr := t49) rfl (checkNarRoot_of rfl t49_ok)

private def st_21084 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 5),(NF [1,2,1] [[0],[]] [] [] 7 7),(NF [1,3,1] [[0,1],[]] [] [] 7 7),(NF [2,0,2] [[1],[]] [] [] 7 7),(NF [2,3,2] [[1],[]] [] [] 7 7),(NF [3,1,3] [[],[0,1]] [] [] 2 7),(NF [3,2,3] [[],[1]] [] [] 2 7)]
private def t52 : NarTree := (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22474 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22320 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)))) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))))))) (DL 0))) (SB (SW 341 0 3 0 0 [3,2,8])) (SB (SW 10852 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (SB (SW 448 0 3 0 0 [3,2,8])) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,0,1,4,6]))) (DG 2 0))))) (DL 0)))) (DF 0) (SB (SW 10898 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (SB (SW 285 0 3 0 0 [3,2,5]))) (SB (SW 10759 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11067 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SB (SW 10062 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 11224 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 4))
private theorem t52_ok : checkNarTree certNarTbl st_21084 1 t52 = true := rfl
private def t51 : NarTree := FR 0 t52 (SB (SW 10758 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 10877 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))
private theorem t51_ok : checkNarTree certNarTbl st_21084 0 t51 = true := checkNarTree_freeze_fast_of rfl t52_ok rfl
private theorem st_21084_ok : ∃ st tr, certNarTbl.get 21084 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21084) (tr := t51) rfl (checkNarRoot_of rfl t51_ok)

private def st_21085 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0],[]] [] [] 7 7),(NF [1,3,1] [[0,1],[0]] [] [] 7 5),(NF [2,0,2] [[1],[]] [] [] 7 7),(NF [2,3,2] [[1],[0]] [] [] 7 7),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0],[1]] [] [] 2 5)]
private def t54 : NarTree := (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22155 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1)) (DG 4 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22032 3 0 2 1 [7,9,8,1,0,6,5,4,2,3])) (DG 4 1)) (DG 4 0))))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22026 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 6 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22005 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22002 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DN (SW 22111 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 4 0))))))) (DL 0))) (DF 4) (DF 4) (SB (SW 10877 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 10936 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 10946 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))))))) (DL 0))))) (SB (SW 10066 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 11205 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 3)) (SB (SW 10848 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 11069 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])))
private theorem t54_ok : checkNarTree certNarTbl st_21085 2 t54 = true := rfl
private def t53 : NarTree := FR 1 t54 (DF 4) (SB (SW 10854 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])) (DF 4) (DF 0) (SB (SW 1255 3 2 0 0 [4,4,8,9,3,6])) (DF 0) (SB (SW 10900 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])) (DF 4)
private theorem t53_ok : checkNarTree certNarTbl st_21085 0 t53 = true := checkNarTree_freeze_fast_of rfl t54_ok rfl
private theorem st_21085_ok : ∃ st tr, certNarTbl.get 21085 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21085) (tr := t53) rfl (checkNarRoot_of rfl t53_ok)

private def sl244 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20111 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23472 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1)))) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22471 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1))))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 4 0))))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22164 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22008 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22034 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])))))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 4 0))))))) (DL 0))) (DF 4) (SB (SW 4471 1 2 0 0 [8,4,3,2,6,7,0])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 8133 1 0 2 0 [8,4,2,3,7,0,9,5,6]))) (DG 1 0)) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 5698 1 0 2 0 [8,4,2,3,7,0,9,5]))) (BP 2 (DG 1 1) (DG 6 0))) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0)))) (DF 4)) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1) (DF 3)) (DF 7) (DF 0) (SB (SW 5210 2 3 1 0 [1,6,9,7,0,3,4,2])) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 11066 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 10897 2 3 0 0 [3,6,5,4,9,8,7,2,1,0])) (DF 4))
]
private theorem sl244_ok : checkNarSlice certNarTbl 21086 sl244 = true := rfl

private def sl245 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20464 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23496 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22178 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1))) (BS 3 (DG 2 0) (DG 7 0)))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3183 1 0 2 0 [9,8,2,1,6,7])) (DG 3 1))) (DG 4 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 5706 1 3 0 0 [6,3,4,7,8,5,0,1])) (DG 4 1))) (DG 3 0)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 4512 2 3 0 0 [3,7,5,4,8,2,0])) (DF 3)) (DF 1) (DF 0) (SB (SW 772 2 3 0 0 [1,5,7,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11000 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])))
]
private theorem sl245_ok : checkNarSlice certNarTbl 21087 sl245 = true := rfl

private def sl246 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20450 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23476 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 5 1))) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22488 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1))) (BS 3 (DG 2 0) (DG 7 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 4345 1 0 2 0 [8,3,2,1,9,6,7])) (DG 4 1))) (DG 5 0)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 5 0) (BP 3 (DN (SW 1199 0 3 0 0 [6,6,1,2,7,9])) (DG 5 1))) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 5) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 6031 3 2 0 0 [5,8,9,6,3,2,1,0])) (DF 4)) (DF 1) (DF 0) (SB (SW 772 2 3 0 0 [1,6,7,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11032 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl246_ok : checkNarSlice certNarTbl 21088 sl246 = true := rfl

private def sl247 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 20451 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23479 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 6 1))) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (BS 3 (DG 2 0) (DG 6 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 4345 1 0 3 0 [5,3,1,2,6,7,9])) (DR 6))) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 1199 0 2 0 0 [7,7,2,1,9,6])) (DG 4 1))) (DR 8)) (DG 0 0)) (DG 2 0)) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1))) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 6031 2 3 0 0 [4,5,6,7,3,1,2,0])) (DF 4)) (DF 1) (DF 0) (SB (SW 772 3 2 0 0 [2,7,9,1])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11001 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])))
]
private theorem sl247_ok : checkNarSlice certNarTbl 21089 sl247 = true := rfl

private def sl248 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20450 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23476 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])))) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22488 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (BS 3 (DG 2 0) (DG 7 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 4345 1 0 3 0 [6,3,1,2,7,8,9])))) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 6025 2 3 0 0 [4,6,7,5,8,3,1,0])) (DF 4)) (DF 1) (DF 0) (SB (SW 999 1 3 0 0 [0,0,3,5,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11056 2 1 3 0 [1,6,7,0,4,3,5,2,9,8])))
]
private theorem sl248_ok : checkNarSlice certNarTbl 21090 sl248 = true := rfl

private def sl249 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 5 1)) (DG 2 0)) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22010 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 7 1)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DN (SW 1091 0 3 0 0 [6,1,2,7,9])) (DR 7)) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 9) (DF 1)) (DF 2) (DF 2) (SB (SW 11040 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 4515 2 0 3 0 [4,6,7,3,5,9,8])) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11044 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl249_ok : checkNarSlice certNarTbl 21091 sl249 = true := rfl

private def sl250 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22150 0 3 1 2 [2,0,1,8,9,3,5,4,7,6])) (DG 5 1)) (DG 2 0)) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 3 0 2 1 [8,9,2,1,0,7,6,5,3,4])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22010 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 1091 1 3 0 0 [6,4,5,7,9])) (DR 7)) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 9) (DF 1)) (DF 2) (DF 2) (SB (SW 11013 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 8941 2 3 0 0 [4,6,7,5,9,8,3,1,0])) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8951 2 1 3 0 [1,6,7,0,4,5,2,9,8])))
]
private theorem sl250_ok : checkNarSlice certNarTbl 21092 sl250 = true := rfl

private def sl251 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22163 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 6 1)) (DG 2 0)) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 6 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22010 3 0 1 2 [7,8,9,2,0,1,3,4,6,5])) (DG 6 1)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DN (SW 1091 3 1 0 0 [6,9,8,5,4])) (DR 6)) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 9) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11050 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4)) (DF 2) (DF 2) (SB (SW 8872 2 1 0 0 [9,6,5,8,4,3,7,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8765 1 2 3 0 [0,3,4,1,6,2,8,9,7])))
]
private theorem sl251_ok : checkNarSlice certNarTbl 21093 sl251 = true := rfl

private def sl252 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 6 0))) (BS 2 (DG 6 1) (DG 6 1))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22480 0 3 1 2 [2,0,1,8,9,3,4,5,7,6])) (DG 4 1)) (DG 2 0)) (DG 6 0))) (BS 2 (DG 1 0) (DG 6 1))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22008 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22034 0 3 1 2 [2,0,1,8,9,3,4,5,7,6])) (DG 7 1)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 6 1))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 1090 0 1 0 0 [5,1,0,6,3])) (DR 7)) (DG 2 0)) (DR 6)))) (DL 0)))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 9) (DF 1)) (DF 2) (DF 2) (SB (SW 8869 2 1 0 0 [9,7,6,5,8,4,3,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 4) (DF 6) (DF 4) (DF 0) (DF 6) (DF 0) (SB (SW 4545 0 2 3 0 [3,1,6,7,4,9,8])) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11006 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])))
]
private theorem sl252_ok : checkNarSlice certNarTbl 21094 sl252 = true := rfl

private def sl253 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22163 3 0 1 2 [7,8,9,2,0,1,4,3,5,6])) (DG 4 1)) (DG 2 0)) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 9 0)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22010 0 3 1 2 [2,0,1,7,8,9,4,3,5,6])) (DG 9 0)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 1091 0 1 0 0 [5,1,0,6,3])) (DG 9 0)) (DG 2 0)) (DG 3 0)))) (DL 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11042 2 0 3 0 [3,6,5,1,0,2,4,9,7,8])) (DF 3)) (DF 2) (DF 2) (SB (SW 8764 1 2 0 0 [8,4,3,9,5,7,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8873 2 1 3 0 [1,5,6,0,3,4,2,9,7])))
]
private theorem sl253_ok : checkNarSlice certNarTbl 21095 sl253 = true := rfl

private def sl254 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22477 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 4 1)) (DG 2 0)) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22033 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22034 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 7 1)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (SB (SW 1539 1 3 0 0 [6,6,3,4,7,9])) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 2) (DF 2) (SB (SW 8766 1 2 0 0 [9,4,3,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 8931 2 0 3 0 [3,6,5,7,1,0,4,8,9])) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 5988 1 2 3 0 [0,3,1,5,7,2,9,8])))
]
private theorem sl254_ok : checkNarSlice certNarTbl 21096 sl254 = true := rfl

private def sl255 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0)) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22179 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22010 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 3 0 0 [6,1,2,7,9]))) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11040 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 4514 2 0 3 0 [4,6,7,3,5,9,8])) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11037 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl255_ok : checkNarSlice certNarTbl 21097 sl255 = true := rfl

private def sl256 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22150 0 3 1 2 [2,0,1,8,9,3,5,4,7,6]))) (DG 2 0)) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22179 3 0 2 1 [8,9,2,1,0,7,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22000 3 0 2 1 [8,9,2,1,0,7,6,5,3,4]))) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 1 3 0 0 [6,4,5,7,9]))) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11013 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 8934 2 3 0 0 [4,6,7,5,9,8,3,1,0])) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8950 2 1 3 0 [1,6,7,0,4,5,2,9,8])))
]
private theorem sl256_ok : checkNarSlice certNarTbl 21098 sl256 = true := rfl

private def sl257 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22163 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)) (DG 4 1))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22179 1 0 2 3 [3,4,0,1,2,5,6,8,7,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22010 3 0 1 2 [7,8,9,2,0,1,3,4,6,5]))) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 3 1 0 0 [6,9,8,5,4]))) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11043 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8872 2 1 0 0 [9,6,5,8,4,3,7,1,2]))) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8764 1 2 3 0 [0,3,4,1,6,2,8,9,7])))
]
private theorem sl257_ok : checkNarSlice certNarTbl 21099 sl257 = true := rfl

private def sl258 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 6 0))) (BS 2 (DG 6 1) (DG 6 1))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22480 0 3 1 2 [2,0,1,8,9,3,4,5,7,6]))) (DG 2 0)) (DG 6 0))) (BS 2 (DG 1 0) (DG 6 1))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22008 0 1 3 2 [0,2,1,3,4,8,9,5,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22034 0 3 1 2 [2,0,1,8,9,3,4,5,7,6]))) (DG 2 0)))) (BS 2 (DG 1 0) (DG 6 1))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1090 0 1 0 0 [5,1,0,6,3]))) (DG 2 0)) (DR 6)))) (DL 0)))) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DR 6)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8869 2 1 0 0 [9,7,6,5,8,4,3,1,2]))) (DF 6) (DF 6) (DF 6) (DF 0) (DF 6) (DF 0) (SB (SW 4544 0 2 3 0 [3,1,6,7,4,9,8])) (DF 6)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11004 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])))
]
private theorem sl258_ok : checkNarSlice certNarTbl 21100 sl258 = true := rfl

private def sl259 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22477 0 3 1 2 [2,0,1,8,9,4,3,5,7,6]))) (DG 2 0)) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22033 0 1 3 2 [0,2,1,4,3,8,9,5,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22034 0 1 3 2 [0,2,1,4,3,8,9,5,6,7]))) (DG 2 0)))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (SB (SW 4873 0 1 3 0 [5,0,2,6,3,4,7,9])) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8766 1 2 0 0 [9,4,3,7,5,8,0,1,2]))) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 8921 2 3 0 0 [3,6,7,5,4,9,8,1,0])) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 5987 1 2 3 0 [0,3,1,5,7,2,9,8])))
]
private theorem sl259_ok : checkNarSlice certNarTbl 21101 sl259 = true := rfl

private def sl260 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20459 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 7 1)) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23473 1 0 3 2 [2,4,3,0,1,8,7,9,5,6])) (DG 4 1)) (BP 3 (DN (SW 22165 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22150 1 0 3 2 [2,4,3,0,1,8,7,9,5,6])) (DG 6 1)) (BP 3 (DN (SW 22179 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 22000 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1091 3 0 0 0 [6,9,7,5,1])) (DR 6))) (DG 3 0)))) (DL 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3182 3 0 1 0 [6,5,1,0,4,3])) (DG 4 1)) (DG 7 1)) (DG 3 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 1) (DF 0) (SB (SW 1000 1 2 0 0 [0,0,2,3,1])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11011 2 3 1 0 [1,5,6,9,7,8,0,3,4,2]))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (SB (SW 11037 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 8950 2 3 0 0 [3,6,5,4,9,7,2,1,0])) (DF 3))
]
private theorem sl260_ok : checkNarSlice certNarTbl 21102 sl260 = true := rfl

private def sl261 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20465 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23477 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22177 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 6 1))) (BS 3 (DG 4 0) (DG 6 0)))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (BP 3 (DN (SW 5772 0 1 3 0 [5,1,0,3,4,6,7,9])) (DG 4 1))) (DG 3 0)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5683 1 0 2 0 [8,4,2,7,0,1,9,6])) (DG 3 1))) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 8116 2 0 1 0 [9,6,5,7,1,0,8,2,4])) (DG 3 1))) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1))) (DF 4)) (DF 1) (DF 0) (SB (SW 1000 1 2 0 0 [0,0,2,3,1])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11035 2 3 1 0 [1,5,6,9,7,8,0,3,4,2]))) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 4507 3 2 0 0 [4,8,9,7,6,5,0])) (DF 3))
]
private theorem sl261_ok : checkNarSlice certNarTbl 21103 sl261 = true := rfl

private def sl262 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22165 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1)) (DG 4 0)) (DG 3 1))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22007 1 0 3 2 [2,4,3,0,1,8,7,9,5,6])) (DG 6 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22000 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0)))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 3 (BP 3 (DN (SW 1091 3 0 0 0 [6,9,7,5,1])) (DR 6)) (DG 4 0)) (DG 3 0)))) (DL 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11047 2 3 1 0 [1,5,6,9,7,8,0,3,4,2]))) (DF 4) (DF 4) (SB (SW 11037 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 4515 2 0 3 0 [3,5,6,2,4,9,8])) (DF 3))
]
private theorem sl262_ok : checkNarSlice certNarTbl 21104 sl262 = true := rfl

private def sl263 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 20042 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 7 1)) (DG 5 0))) (BS 2 (DG 5 1) (DG 5 1))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23474 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 3 1)) (BP 3 (DN (SW 22166 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 3 1))) (DG 5 0))) (BS 2 (DG 1 0) (DG 5 1))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22152 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 6 1)) (BP 3 (DN (SW 22008 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 22034 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 6 1))))) (BS 2 (DG 1 0) (DG 5 1))))) (DL 0))) (DF 1) (SB (SW 1862 3 1 0 0 [6,6,9,8,5,5,3])) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8134 3 0 1 0 [6,9,7,8,4,1,0,5,2])) (DG 3 1)) (DG 7 1)) (DR 5)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 0) (DF 5) (DF 0) (SB (SW 8984 3 2 0 0 [3,8,9,7,5,4,2,1,0])) (DF 3)) (DF 1) (DF 0) (SB (SW 5122 1 3 2 0 [0,2,3,8,7,9,1,4])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10995 2 1 3 0 [1,4,5,6,0,2,3,9,8,7]))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 11004 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DF 3))
]
private theorem sl263_ok : checkNarSlice certNarTbl 21105 sl263 = true := rfl

private def sl264 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20461 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0))) (BS 2 (DG 5 1) (DG 5 1))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23480 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 5 0))) (BS 2 (DG 1 0) (DG 5 1))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (BS 3 (DG 3 0) (DG 6 0)))) (BS 2 (DG 1 0) (DG 5 1))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (DN (SW 5683 1 0 2 0 [8,3,2,7,0,1,9,6])) (DG 5 0))) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 8116 2 0 1 0 [9,6,4,7,1,0,8,2,3])) (DG 5 0))) (DG 3 0)) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0)))) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 5) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 3 0) (BP 3 (DN (SW 4351 1 3 0 0 [5,3,6,9,7,4,1])) (DG 3 1))) (DR 5)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3))) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 4507 3 2 0 0 [3,8,9,7,6,4,0])) (DF 3)) (DF 1) (DF 0) (SB (SW 3087 1 3 2 0 [0,2,3,7,9,1])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11002 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])))
]
private theorem sl264_ok : checkNarSlice certNarTbl 21106 sl264 = true := rfl

private def sl265 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 7 1) (DG 3 0)) (DG 5 0))) (BS 2 (DG 5 1) (DG 5 1))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22166 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 5 0))) (BS 2 (DG 1 0) (DG 5 1))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22033 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 6 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 22034 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 6 1)) (DG 3 0)))) (BS 2 (DG 1 0) (DG 5 1))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DN (SW 1090 0 1 0 0 [4,1,0,5,2])) (DR 6)) (DG 3 0)) (DR 5)))) (DL 0)))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 9) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 0) (DF 5) (DF 0) (SB (SW 4545 0 2 3 0 [2,1,5,6,3,9,8])) (DF 3)) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8870 2 1 3 0 [1,4,5,6,0,2,3,9,7]))) (DF 3) (DF 3) (SB (SW 11004 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl265_ok : checkNarSlice certNarTbl 21107 sl265 = true := rfl

private def sl266 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 5 1)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22179 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 7 1)) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DN (SW 1091 0 3 0 0 [6,1,2,7,9])) (DR 7)) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (SB (SW 11101 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 4) (DF 4) (DF 5) (DF 0) (DF 4) (DF 0) (SB (SW 4525 2 0 3 0 [4,6,7,3,5,9,8])) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11102 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])))
]
private theorem sl266_ok : checkNarSlice certNarTbl 21108 sl266 = true := rfl

private def sl267 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 4 0) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22179 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0)))) (BS 2 (DG 1 0) (DG 4 0))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 3 0 0 [6,1,2,7,9]))) (DG 2 0)) (DG 4 0)))) (DL 0)))) (DF 1) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11101 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DF 4) (DF 4) (SB (SW 395 2 0 0 0 [4,1,0])) (DF 0) (DF 4) (DF 0) (SB (SW 4524 2 0 3 0 [4,6,7,3,5,9,8])) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11100 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])))
]
private theorem sl267_ok : checkNarSlice certNarTbl 21109 sl267 = true := rfl

private def sl268 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20465 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23477 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22177 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 6 1))))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 5683 1 0 2 0 [8,4,2,7,0,1,9,6])))) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 8116 2 0 1 0 [9,6,5,7,1,0,8,2,4])))) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0)))) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 1) (DF 0) (SB (SW 999 1 2 0 0 [0,0,2,3,1])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11099 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (DF 3) (DF 3) (DF 4) (DF 0) (DF 3) (DF 0) (SB (SW 4312 2 0 3 0 [3,5,1,0,4,9,7])) (DF 3))
]
private theorem sl268_ok : checkNarSlice certNarTbl 21110 sl268 = true := rfl

private def sl269 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0)))) (BS 2 (DG 3 0) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22165 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1)) (DG 4 0)))) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22007 1 0 3 2 [2,4,3,0,1,8,7,9,5,6])) (DG 6 1)) (DG 4 0)))) (BS 2 (DG 1 0) (DG 3 0))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 3 (BP 3 (DN (SW 1091 3 0 0 0 [6,9,7,5,1])) (DR 6)) (DG 4 0)) (DG 3 0)))) (DL 0)))) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11103 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (DF 4) (DF 4) (SB (SW 11100 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 3) (DF 3) (DF 4) (DF 0) (DF 3) (DF 0) (SB (SW 4525 2 0 3 0 [3,5,6,2,4,9,8])) (DF 3))
]
private theorem sl269_ok : checkNarSlice certNarTbl 21111 sl269 = true := rfl

private def st_21112 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[1]] [] [] 2 5),(NF [2,3,2] [[0,1],[0,1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0,1],[0,1]] [] [] 2 5)]
private def t58 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22032 0 3 2 1 [2,1,0,9,8,6,7,3,5,4])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 22001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DN (SW 22109 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DN (SW 22108 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22110 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DN (SW 23489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 11115 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 11076 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 10944 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 11092 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DN (SW 11201 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))))) (DL 0)))))
private theorem t58_ok : checkNarTree certNarTbl st_21112 7 t58 = true := rfl
private def t57 : NarTree := FR 2 t58 (DF 1) (DF 1) (SB (SW 11229 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DN (SW 11076 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DN (SW 10944 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10943 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DN (SW 10956 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))
private theorem t57_ok : checkNarTree certNarTbl st_21112 3 t57 = true := checkNarTree_freeze_fast_of rfl t58_ok rfl
private def t56 : NarTree := FR 1 t57 (DF 4) (SB (SW 11215 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 4) (DF 0) (SB (SW 1131 3 2 0 0 [5,8,9,4,7])) (DF 0) (SB (SW 11253 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 4)
private theorem t56_ok : checkNarTree certNarTbl st_21112 1 t56 = true := checkNarTree_freeze_fast_of rfl t57_ok rfl
private def t55 : NarTree := FR 0 t56 (SB (SW 10917 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11120 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem t55_ok : checkNarTree certNarTbl st_21112 0 t55 = true := checkNarTree_freeze_fast_of rfl t56_ok rfl
private theorem st_21112_ok : ∃ st tr, certNarTbl.get 21112 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21112) (tr := t55) rfl (checkNarRoot_of rfl t55_ok)

private def st_21113 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [2,1,2] [[0],[0,1]] [] [] 2 7),(NF [2,3,2] [[0,1],[0,1]] [] [] 2 5),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0,1],[0,1]] [] [] 2 5)]
private def t62 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22006 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 3 2 1 [2,1,0,7,9,8,6,5,3,4])) (DN (SW 22005 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DN (SW 22108 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22001 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DN (SW 22110 0 2 3 1 [1,2,0,6,5,7,9,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22107 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DN (SW 23489 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11118 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DN (SW 10938 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DN (SW 10951 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10944 3 0 1 0 [6,9,7,8,2,1,0,5,3,4])) (DN (SW 11201 3 0 1 0 [6,9,7,8,2,1,0,5,3,4]))) (DG 2 0))))) (DL 0)))))
private theorem t62_ok : checkNarTree certNarTbl st_21113 11 t62 = true := rfl
private def t61 : NarTree := FR 1 t62 (DF 4) (SB (SW 11217 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 0 2 0 0 [3,0,1,4,5])) (DG 8 0)) (DG 2 0)) (DR 4)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 3 (BP 3 (DN (SW 49 0 0 0 0 [3,1])) (DG 6 0)) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))) (DF 0) (SB (SW 11254 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 4)
private theorem t61_ok : checkNarTree certNarTbl st_21113 9 t61 = true := checkNarTree_freeze_fast_of rfl t62_ok rfl
private def t60 : NarTree := FR 3 t61 (DF 2) (DF 2) (SB (SW 11132 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 10936 0 2 1 0 [7,2,1,0,9,6,5,8,3,4])) (DN (SW 10942 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10937 0 2 1 0 [7,2,1,0,9,6,5,8,3,4])) (DN (SW 10955 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) (DG 1 0))))) (DL 0))) (DF 4) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [3,7,0])) (DN (SW 51 2 0 0 0 [4,6]))) (DG 1 0))) (DL 0)))) (DF 4) (DF 0) (DF 8) (DF 0) (DF 8) (DF 4)) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))
private theorem t60_ok : checkNarTree certNarTbl st_21113 1 t60 = true := checkNarTree_freeze_fast_of rfl t61_ok rfl
private def t59 : NarTree := FR 0 t60 (SB (SW 10802 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10967 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem t59_ok : checkNarTree certNarTbl st_21113 0 t59 = true := checkNarTree_freeze_fast_of rfl t60_ok rfl
private theorem st_21113_ok : ∃ st tr, certNarTbl.get 21113 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21113) (tr := t59) rfl (checkNarRoot_of rfl t59_ok)

private def st_21114 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[0,1]] [] [] 2 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[1]] [] [] 2 5),(NF [2,1,2] [[0],[0,1]] [] [] 2 5),(NF [2,3,2] [[0,1],[0,1]] [] [] 2 5),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5)]
private def t66 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22006 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DN (SW 22001 2 0 1 3 [5,6,7,1,0,2,3,4,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22005 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DN (SW 22110 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22001 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DN (SW 22107 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22108 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DN (SW 23489 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 11125 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 9) (BP 1 (BS 2 (BP 2 (DN (SW 11076 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DN (SW 10943 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10944 0 2 1 0 [8,2,1,0,5,7,6,9,3,4])) (DN (SW 10956 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (DG 1 0))))) (DL 0)))))
private theorem t66_ok : checkNarTree certNarTbl st_21114 7 t66 = true := rfl
private def t65 : NarTree := FR 1 t66 (DF 3) (SB (SW 11212 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 3) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 2 3 0 0 [3,6,7,4,9])) (DR 4)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [3,6])) (DR 3)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))) (DF 0) (SB (SW 11344 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 3)
private theorem t65_ok : checkNarTree certNarTbl st_21114 5 t65 = true := checkNarTree_freeze_fast_of rfl t66_ok rfl
private def t64 : NarTree := FR 2 t65 (DF 1) (DF 1) (SB (SW 10968 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 10936 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DN (SW 10937 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 10942 0 3 1 0 [5,1,2,0,7,8,9,6,4,3])) (DN (SW 10955 0 3 1 0 [5,1,2,0,7,8,9,6,4,3]))) (DG 2 0))))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 3 (BP 3 (DN (SW 172 3 0 0 0 [3,5,7])) (DN (SW 170 3 0 0 0 [3,5,7]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 0) (DF 3) (DF 0) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))
private theorem t64_ok : checkNarTree certNarTbl st_21114 1 t64 = true := checkNarTree_freeze_fast_of rfl t65_ok rfl
private def t63 : NarTree := FR 0 t64 (SB (SW 11147 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11134 1 2 3 0 [0,3,4,1,6,5,7,2,9,8]))
private theorem t63_ok : checkNarTree certNarTbl st_21114 0 t63 = true := checkNarTree_freeze_fast_of rfl t64_ok rfl
private theorem st_21114_ok : ∃ st tr, certNarTbl.get 21114 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21114) (tr := t63) rfl (checkNarRoot_of rfl t63_ok)

private def st_21115 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[]] [] [] 7 7),(NF [2,0,2] [[0,1],[1]] [] [] 2 7),(NF [2,3,2] [[0,1],[1]] [] [] 2 7),(NF [3,1,3] [[],[0,1]] [] [] 2 7),(NF [3,2,3] [[1],[0,1]] [] [] 2 7)]
private def t68 : NarTree := (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22032 0 3 2 1 [2,1,0,9,8,6,7,3,5,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22110 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11230 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10938 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10943 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))))) (DL 0))))) (DF 4) (SB (SW 11223 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 4) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 1090 0 2 0 0 [3,0,1,4,6]))) (DG 2 0)) (DR 4)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [3,5,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))) (DF 0) (SB (SW 11255 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 4)) (SB (SW 10793 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11115 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])))
private theorem t68_ok : checkNarTree certNarTbl st_21115 1 t68 = true := rfl
private def t67 : NarTree := FR 0 t68 (SB (SW 10915 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11112 1 3 2 0 [0,3,5,4,2,8,9,1,7,6]))
private theorem t67_ok : checkNarTree certNarTbl st_21115 0 t67 = true := checkNarTree_freeze_fast_of rfl t68_ok rfl
private theorem st_21115_ok : ∃ st tr, certNarTbl.get 21115 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21115) (tr := t67) rfl (checkNarRoot_of rfl t67_ok)

private def sl270 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22032 0 2 3 1 [1,2,0,7,6,8,9,3,4,5]))) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22002 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22108 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11111 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10938 1 3 0 0 [6,4,5,3,7,9,8,0,2,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10951 3 0 1 0 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))))) (DL 0))))) (SB (SW 11206 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11229 0 1 2 0 [8,2,0,1,3,5,4,9,6,7]))) (DF 4) (SB (SW 11221 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 4) (DF 0) (SB (SW 1256 2 3 0 0 [4,4,6,7,5,9])) (DF 0) (SB (SW 11256 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 4)) (SB (SW 10792 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11113 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])))
]
private theorem sl270_ok : checkNarSlice certNarTbl 21116 sl270 = true := rfl

private def st_21117 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [2,1,2] [[0],[0,1]] [] [] 2 7),(NF [2,3,2] [[0,1],[1]] [] [] 2 5),(NF [3,0,3] [[1],[1]] [] [] 2 7),(NF [3,1,3] [[],[0,1]] [] [] 2 7),(NF [3,2,3] [[1],[0,1]] [] [] 2 7)]
private def t70 : NarTree := (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 3 2 1 [2,1,0,7,9,8,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22107 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11119 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10938 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10944 3 0 1 0 [6,9,7,8,2,1,0,5,3,4]))) (DG 2 0))))) (DL 0))))) (DF 4) (SB (SW 11222 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 4) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 2 0 0 [3,0,1,4,5]))) (DG 2 0)) (DR 4)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 3 (BP 3 (DG 2 1) (DN (SW 49 0 0 0 0 [3,1]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))) (DF 0) (SB (SW 11257 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 4)) (SB (SW 10919 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11132 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])))
private theorem t70_ok : checkNarTree certNarTbl st_21117 1 t70 = true := rfl
private def t69 : NarTree := FR 0 t70 (SB (SW 10803 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10968 1 2 3 0 [0,3,4,1,5,6,2,8,9,7]))
private theorem t69_ok : checkNarTree certNarTbl st_21117 0 t69 = true := checkNarTree_freeze_fast_of rfl t70_ok rfl
private theorem st_21117_ok : ∃ st tr, certNarTbl.get 21117 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21117) (tr := t69) rfl (checkNarRoot_of rfl t69_ok)

private def st_21118 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,3,1] [[0,1],[]] [] [] 7 7),(NF [2,0,2] [[0,1],[1]] [] [] 2 5),(NF [2,1,2] [[0],[0,1]] [] [] 2 5),(NF [2,3,2] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[],[0,1]] [] [] 2 7),(NF [3,2,3] [[1],[0,1]] [] [] 2 7)]
private def t73 : NarTree := (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 2 0 3 1 [5,7,6,1,2,0,9,8,3,4]))) (DG 2 0)) (DG 6 0)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 2 0 3 1 [5,7,6,1,2,0,9,8,3,4]))) (DG 2 0)) (DG 6 0)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 2 3 1 [1,2,0,5,7,6,9,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 0 1 3 2 [0,2,1,3,4,8,9,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 2 0 3 1 [5,7,6,1,2,0,9,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22110 0 3 2 1 [2,1,0,9,8,5,7,6,3,4]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 6) (SB (SW 11226 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 6) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 3 0 0 [3,0,2,4,8]))) (DG 2 0)) (DG 6 0)) (DG 1 0))) (DL 0)))) (DF 0) (SB (SW 11258 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 6)) (DF 1) (DF 1) (SB (SW 11131 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10936 0 3 1 0 [5,1,2,0,7,9,8,6,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10937 0 3 1 0 [5,1,2,0,7,9,8,6,3,4]))) (DG 2 0))))) (DL 0))) (DF 6) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 3 (BP 3 (DG 2 1) (DN (SW 172 0 0 0 0 [3,5,0]))) (DG 2 0))) (DL 0)))) (DF 6) (DF 0) (DF 6) (DF 0) (DF 6) (DF 6))))
private theorem t73_ok : checkNarTree certNarTbl st_21118 9 t73 = true := rfl
private def t72 : NarTree := FR 3 t73 (SB (SW 10799 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11118 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))
private theorem t72_ok : checkNarTree certNarTbl st_21118 1 t72 = true := checkNarTree_freeze_fast_of rfl t73_ok rfl
private def t71 : NarTree := FR 0 t72 (SB (SW 10796 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10963 1 3 2 0 [0,3,4,2,8,9,1,6,7,5]))
private theorem t71_ok : checkNarTree certNarTbl st_21118 0 t71 = true := checkNarTree_freeze_fast_of rfl t72_ok rfl
private theorem st_21118_ok : ∃ st tr, certNarTbl.get 21118 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21118) (tr := t71) rfl (checkNarRoot_of rfl t71_ok)

private def st_21119 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [0,3,0] [[1],[1]] [] [] 2 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[]] [] [] 7 7),(NF [2,0,2] [[0,1],[1]] [] [] 2 5),(NF [2,1,2] [[0],[0,1]] [] [] 2 5),(NF [2,3,2] [[0,1],[1]] [] [] 2 5),(NF [3,0,3] [[1],[1]] [] [] 2 7),(NF [3,1,3] [[],[0,1]] [] [] 2 7)]
private def t75 : NarTree := (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0)) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0)) (DG 3 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 2 1 3 [1,0,2,5,6,7,3,4,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 0 3 1 2 [2,0,1,8,9,4,3,5,7,6]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22108 0 3 1 2 [2,0,1,8,9,4,3,5,7,6]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 3) (SB (SW 11219 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 3) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 2 3 0 0 [3,6,7,4,9]))) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0)))) (DF 0) (SB (SW 11270 3 0 2 0 [4,9,8,2,0,1,3,7,5,6])) (DF 3)) (DF 1) (DF 1) (SB (SW 10964 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10936 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 10942 0 3 1 0 [5,1,2,0,7,8,9,6,4,3]))) (DG 2 0))))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 3 (BP 3 (DG 2 1) (DN (SW 172 3 0 0 0 [3,5,7]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 0) (DF 3) (DF 0) (DF 6) (DF 3)))) (SB (SW 10806 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11125 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])))
private theorem t75_ok : checkNarTree certNarTbl st_21119 1 t75 = true := rfl
private def t74 : NarTree := FR 0 t75 (SB (SW 10812 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11133 1 3 2 0 [0,4,3,2,9,8,1,6,7,5]))
private theorem t74_ok : checkNarTree certNarTbl st_21119 0 t74 = true := checkNarTree_freeze_fast_of rfl t75_ok rfl
private theorem st_21119_ok : ∃ st tr, certNarTbl.get 21119 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21119) (tr := t74) rfl (checkNarRoot_of rfl t74_ok)

private def st_21120 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[1]] [] [] 2 7),(NF [2,3,2] [[0],[0,1]] [] [] 2 7),(NF [3,0,3] [[0,1],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0,1],[0]] [] [] 7 7)]
private def t79 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22151 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)) (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1))) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22032 3 0 2 1 [7,9,8,1,0,6,5,4,2,3])) (DG 4 1))) (DG 3 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22027 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22032 1 2 0 3 [3,2,4,5,6,0,1,8,9,7]))) (BP 3 (DN (SW 21999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22002 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 22001 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DN (SW 22108 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22002 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DN (SW 22111 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])))) (BS 3 (DG 4 0) (BP 3 (DN (SW 22110 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DN (SW 23491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11086 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10938 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DN (SW 10951 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DN (SW 10943 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DN (SW 10959 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))))))) (DL 0)))))
private theorem t79_ok : checkNarTree certNarTbl st_21120 11 t79 = true := rfl
private def t78 : NarTree := FR 0 t79 (SB (SW 11140 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11089 1 3 2 0 [0,2,4,3,8,7,9,1,6,5]))
private theorem t78_ok : checkNarTree certNarTbl st_21120 10 t78 = true := checkNarTree_freeze_fast_of rfl t79_ok rfl
private def t77 : NarTree := FR 3 t78 (DF 4) (SB (SW 10915 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (SB (SW 1256 2 0 0 0 [9,9,6,5,7,1])) (DF 4) (SB (SW 11112 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4)
private theorem t77_ok : checkNarTree certNarTbl st_21120 2 t77 = true := checkNarTree_freeze_fast_of rfl t78_ok rfl
private def t76 : NarTree := FR 1 t77 (DF 3) (SB (SW 10792 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 3) (DF 0) (SB (SW 1539 3 2 0 0 [4,4,8,9,3,6])) (DF 0) (SB (SW 11113 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 3)
private theorem t76_ok : checkNarTree certNarTbl st_21120 0 t76 = true := checkNarTree_freeze_fast_of rfl t77_ok rfl
private theorem st_21120_ok : ∃ st tr, certNarTbl.get 21120 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21120) (tr := t76) rfl (checkNarRoot_of rfl t76_ok)

private def st_21121 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0,1],[0]] [] [] 7 5),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[0,1],[1]] [] [] 2 7),(NF [2,3,2] [[0,1],[0,1]] [] [] 2 7),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0,1],[0,1]] [] [] 2 5)]
private def t83 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1)) (DG 4 0)) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22032 3 0 2 1 [7,9,8,1,0,6,5,4,2,3])) (DG 4 1)) (DG 4 0)) (DG 3 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22005 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22001 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DN (SW 22108 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22002 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DN (SW 22111 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22110 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DN (SW 23491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11231 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 3 (BP 3 (DN (SW 10938 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DN (SW 10951 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 10943 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DN (SW 10959 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0))))) (DL 0)))))
private theorem t83_ok : checkNarTree certNarTbl st_21121 11 t83 = true := rfl
private def t82 : NarTree := FR 3 t83 (DF 4) (DF 4) (SB (SW 11112 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 10936 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DN (SW 10942 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10946 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DN (SW 10972 0 1 2 0 [7,0,1,8,2,4,3,9,5,6]))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))
private theorem t82_ok : checkNarTree certNarTbl st_21121 3 t82 = true := checkNarTree_freeze_fast_of rfl t83_ok rfl
private def t81 : NarTree := FR 0 t82 (SB (SW 11144 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11121 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))
private theorem t81_ok : checkNarTree certNarTbl st_21121 2 t81 = true := checkNarTree_freeze_fast_of rfl t82_ok rfl
private def t80 : NarTree := FR 1 t81 (DF 3) (SB (SW 11211 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 3) (DF 0) (SB (SW 1131 3 2 0 0 [4,8,9,3,6])) (DF 0) (SB (SW 11259 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 3)
private theorem t80_ok : checkNarTree certNarTbl st_21121 0 t80 = true := checkNarTree_freeze_fast_of rfl t81_ok rfl
private theorem st_21121_ok : ∃ st tr, certNarTbl.get 21121 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21121) (tr := t80) rfl (checkNarRoot_of rfl t80_ok)

private def st_21122 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 5),(NF [2,0,2] [[0,1],[1]] [] [] 2 5),(NF [2,1,2] [[0],[0,1]] [] [] 2 5),(NF [2,3,2] [[0],[0,1]] [] [] 2 5),(NF [3,0,3] [[0,1],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0,1],[0]] [] [] 7 7)]
private def t87 : NarTree := (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22154 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) (DG 3 1)) (BP 3 (DN (SW 22026 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1))) (DG 5 0)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22006 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1))) (DG 5 0)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22027 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) (DN (SW 22032 2 1 0 3 [5,4,6,2,3,1,0,9,8,7]))) (BP 3 (DN (SW 21999 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DN (SW 22002 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 22005 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DN (SW 22111 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22001 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DN (SW 22108 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])))) (BS 3 (DG 3 0) (BP 3 (DN (SW 22110 3 0 2 1 [7,9,8,1,0,6,4,5,3,2])) (DN (SW 23491 0 2 1 3 [1,0,4,5,6,2,3,7,9,8]))))) (DG 1 0))))) (DL 0))) (DF 3) (SB (SW 10916 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 3) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DL 3) (BP 3 (DN (SW 1091 3 0 0 0 [3,8,7,2,0])) (DR 3))) (DG 5 0)) (DG 1 0))) (DL 0)))) (DF 0) (SB (SW 11114 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 3))
private theorem t87_ok : checkNarTree certNarTbl st_21122 13 t87 = true := rfl
private def t86 : NarTree := FR 2 t87 (DF 1) (DF 1) (SB (SW 11084 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10936 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DN (SW 10946 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])))) (BS 3 (DG 3 0) (BP 3 (DN (SW 10937 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DN (SW 10958 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))))))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 3 (DL 3) (BP 3 (DN (SW 172 0 0 0 0 [2,4,0])) (DN (SW 51 3 0 0 0 [3,8]))))) (DL 0)))) (DF 3) (DF 0) (DF 5) (DF 0) (DF 5) (DF 3)))
private theorem t86_ok : checkNarTree certNarTbl st_21122 9 t86 = true := checkNarTree_freeze_fast_of rfl t87_ok rfl
private def t85 : NarTree := FR 0 t86 (SB (SW 11142 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11095 1 3 2 0 [0,2,3,8,7,9,1,5,6,4]))
private theorem t85_ok : checkNarTree certNarTbl st_21122 8 t85 = true := checkNarTree_freeze_fast_of rfl t86_ok rfl
private def t84 : NarTree := FR 3 t85 (DF 3) (SB (SW 10796 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (SB (SW 1256 2 0 0 0 [9,9,6,4,7,1])) (DF 3) (SB (SW 10963 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3)
private theorem t84_ok : checkNarTree certNarTbl st_21122 0 t84 = true := checkNarTree_freeze_fast_of rfl t85_ok rfl
private theorem st_21122_ok : ∃ st tr, certNarTbl.get 21122 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21122) (tr := t84) rfl (checkNarRoot_of rfl t84_ok)

private def st_21123 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[0,1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,3,1] [[0,1],[0]] [] [] 7 5),(NF [2,0,2] [[0,1],[1]] [] [] 2 5),(NF [2,1,2] [[0],[0,1]] [] [] 2 5),(NF [2,3,2] [[0,1],[0,1]] [] [] 2 5),(NF [3,0,3] [[0,1],[1]] [] [] 2 5),(NF [3,1,3] [[0],[0,1]] [] [] 2 5),(NF [3,2,3] [[0,1],[0,1]] [] [] 2 5)]
private def t91 : NarTree := (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22006 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21999 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DN (SW 22005 2 0 1 3 [4,5,6,1,0,2,3,9,7,8]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 22005 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DN (SW 22114 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22001 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DN (SW 22108 2 0 1 3 [4,5,6,1,0,2,3,9,7,8]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 22110 3 0 2 1 [7,9,8,1,0,6,4,5,3,2])) (DN (SW 23491 0 2 1 3 [1,0,4,5,6,2,3,7,9,8]))) (DG 3 0))) (DG 1 0))))) (DL 0))) (DF 3) (SB (SW 11213 3 2 0 0 [3,8,9,7,6,5,4,2,1,0])) (DF 3) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1091 3 0 0 0 [3,8,7,2,0])) (DR 3)) (DL 3)) (DG 5 0)) (DG 1 0))) (DL 0)))) (DF 0) (SB (SW 11260 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 3))
private theorem t91_ok : checkNarTree certNarTbl st_21123 13 t91 = true := rfl
private def t90 : NarTree := FR 3 t91 (DF 3) (DF 3) (SB (SW 10963 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 10936 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DN (SW 10946 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 10942 2 0 1 0 [9,6,4,5,7,1,0,8,2,3])) (DN (SW 10972 0 2 1 0 [7,1,0,9,4,6,5,8,2,3]))) (DG 1 0))))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [2,6,0])) (DN (SW 172 0 0 0 0 [2,6,0]))) (DG 1 0))) (DL 0)))) (DF 3) (DF 0) (DF 3) (DF 0) (DF 8) (DF 3)))
private theorem t90_ok : checkNarTree certNarTbl st_21123 5 t90 = true := checkNarTree_freeze_fast_of rfl t91_ok rfl
private def t89 : NarTree := FR 2 t90 (DF 1) (DF 1) (SB (SW 11133 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DN (SW 10936 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DN (SW 10946 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 10937 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DN (SW 10958 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (DG 3 0))))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 3 (BP 3 (DN (SW 172 0 0 0 0 [2,4,0])) (DN (SW 51 3 0 0 0 [3,8]))) (DL 3))) (DL 0)))) (DF 3) (DF 0) (DF 5) (DF 0) (DF 5) (DF 3)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)))
private theorem t89_ok : checkNarTree certNarTbl st_21123 1 t89 = true := checkNarTree_freeze_fast_of rfl t90_ok rfl
private def t88 : NarTree := FR 0 t89 (SB (SW 10805 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11124 1 3 2 0 [0,2,3,8,7,9,1,5,6,4]))
private theorem t88_ok : checkNarTree certNarTbl st_21123 0 t88 = true := checkNarTree_freeze_fast_of rfl t89_ok rfl
private theorem st_21123_ok : ∃ st tr, certNarTbl.get 21123 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21123) (tr := t88) rfl (checkNarRoot_of rfl t88_ok)

private def sl271 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22471 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1))) (DG 3 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 4 0) (DG 4 0)) (DG 3 1)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22008 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22034 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])))) (BS 3 (DG 4 0) (DG 6 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 4 0) (DG 4 0)) (BS 3 (DG 4 0) (DG 4 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11005 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8985 1 3 2 0 [0,2,4,3,7,9,1,6,5]))) (DF 4) (SB (SW 1256 2 0 0 0 [9,9,6,5,7,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 3) (DF 4) (DF 3) (DF 0) (DF 4) (DF 0) (SB (SW 6035 3 0 2 0 [4,8,7,9,2,0,3,6])) (DF 3))
]
private theorem sl271_ok : checkNarSlice certNarTbl 21124 sl271 = true := rfl

private def sl272 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22164 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) (DG 3 1))) (DG 5 0)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (DG 5 0)) (DG 1 0))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22008 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) (DN (SW 22034 2 1 0 3 [5,4,6,2,3,1,0,9,8,7])))) (BS 3 (DG 3 0) (DG 6 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 3 0) (DG 3 0))) (DG 1 0))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 8927 3 0 2 0 [3,8,7,9,2,0,1,6,5])) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8767 1 3 2 0 [0,2,3,7,9,1,5,6,4]))) (DF 3) (SB (SW 1256 2 0 0 0 [9,9,6,4,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 1) (SB (SW 5987 1 3 0 0 [5,3,6,9,7,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6))
]
private theorem sl272_ok : checkNarSlice certNarTbl 21125 sl272 = true := rfl

private def sl273 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22320 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22002 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (SB (SW 10791 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11111 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SB (SW 11224 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11230 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SB (SW 341 0 3 0 0 [3,2,8])) (SB (SW 11227 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (SB (SW 448 0 3 0 0 [3,2,8])) (DF 0) (SB (SW 3694 0 3 2 0 [3,2,5,8,9,4,7])) (DF 0) (SB (SW 11261 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (SB (SW 285 0 2 0 0 [3,1,4]))) (SB (SW 10790 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11110 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))
]
private theorem sl273_ok : checkNarSlice certNarTbl 21126 sl273 = true := rfl

private def sl274 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22006 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 3 2 1 [2,1,0,7,9,8,6,5,3,4]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (SB (SW 341 0 2 0 0 [3,1,5])) (SB (SW 11228 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (SB (SW 448 0 2 0 0 [3,1,5])) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 2 0 0 [3,0,1,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0)))) (DF 0) (SB (SW 11262 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (SB (SW 285 0 2 0 0 [3,1,4]))) (SB (SW 10800 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11119 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 10811 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11131 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (SB (SW 10797 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10964 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])))
]
private theorem sl274_ok : checkNarSlice certNarTbl 21127 sl274 = true := rfl

private def st_21128 : NState := [(NF [0,1,0] [[],[0,1]] [] [] 2 7),(NF [0,2,0] [[1],[1]] [] [] 2 7),(NF [1,0,1] [[0,1],[]] [] [] 7 7),(NF [1,2,1] [[0,1],[]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 5),(NF [2,0,2] [[1],[1]] [] [] 2 7),(NF [2,3,2] [[],[0,1]] [] [] 2 7),(NF [3,0,3] [[0,1],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0,1],[]] [] [] 7 7)]
private def t93 : NarTree := (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22151 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)) (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1)))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22032 3 0 2 1 [7,9,8,1,0,6,5,4,2,3])) (DG 4 1)))) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22027 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22032 1 2 0 3 [3,2,4,5,6,0,1,8,9,7]))) (BP 3 (DN (SW 21999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22002 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22002 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DN (SW 22111 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))))) (DG 1 0))))) (DL 0))) (SB (SW 10910 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11086 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (SB (SW 10910 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11086 1 3 2 0 [0,2,4,3,8,7,9,1,6,5]))) (DF 4) (SB (SW 10790 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (SB (SW 4540 2 0 1 0 [9,6,5,7,1,3,4])) (DF 4) (SB (SW 11110 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4))
private theorem t93_ok : checkNarTree certNarTbl st_21128 2 t93 = true := rfl
private def t92 : NarTree := FR 1 t93 (DF 4) (SB (SW 10790 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 4) (DF 0) (SB (SW 4540 0 2 3 0 [2,0,1,3,5,7,8])) (DF 0) (SB (SW 11110 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 4)
private theorem t92_ok : checkNarTree certNarTbl st_21128 0 t92 = true := checkNarTree_freeze_fast_of rfl t93_ok rfl
private theorem st_21128_ok : ∃ st tr, certNarTbl.get 21128 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21128) (tr := t92) rfl (checkNarRoot_of rfl t92_ok)

private def sl275 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22032 3 0 2 1 [7,9,8,1,0,6,5,4,2,3])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 22005 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22002 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DN (SW 22111 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 4 0))) (DG 1 0))))) (DL 0))) (DF 4) (DF 4) (SB (SW 11110 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10936 1 2 0 0 [8,4,3,2,9,6,5,7,0,1]))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DN (SW 10946 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))) (DG 1 0))))) (DL 0))))) (SB (SW 11205 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11231 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (SB (SW 10916 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11114 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (DF 4) (SB (SW 11218 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 4) (DF 0) (SB (SW 1256 3 2 0 0 [4,4,8,9,3,6])) (DF 0) (SB (SW 11265 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 4))
]
private theorem sl275_ok : checkNarSlice certNarTbl 21129 sl275 = true := rfl

private def sl276 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22471 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 4 0))) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22008 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22034 1 2 0 3 [3,2,4,5,6,0,1,8,9,7]))))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 4 0))) (DG 1 0))))) (DL 0))) (DF 4) (SB (SW 4540 2 0 1 0 [9,6,5,7,1,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 6 0)) (DG 1 0)) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0)))) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11005 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8984 1 3 2 0 [0,2,4,3,7,9,1,6,5]))) (DF 4) (DF 4) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 8917 3 2 0 0 [4,8,9,7,3,6,5,2,0])) (DF 4))
]
private theorem sl276_ok : checkNarSlice certNarTbl 21130 sl276 = true := rfl

private def sl277 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20464 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23496 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) (DG 4 1))) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22178 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1))) (BS 3 (DG 2 0) (DG 7 0))))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 3183 1 0 2 0 [9,8,2,1,6,7])) (DG 3 1)))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 5706 1 3 0 0 [6,3,4,7,8,5,0,1])) (DG 4 1)))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (SB (SW 772 2 3 0 0 [1,5,7,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10981 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])))
]
private theorem sl277_ok : checkNarSlice certNarTbl 21131 sl277 = true := rfl

private def sl278 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20450 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23476 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 5 1))) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22488 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1))) (BS 3 (DG 2 0) (DG 7 0))))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 4345 1 0 2 0 [8,3,2,1,9,6,7])) (DG 4 1)))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 1199 0 3 0 0 [6,6,1,2,7,9])) (DG 5 1)))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 0) (SB (SW 772 2 3 0 0 [1,6,7,2])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11031 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl278_ok : checkNarSlice certNarTbl 21132 sl278 = true := rfl

private def sl279 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 20451 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23479 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 6 1))) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (BS 3 (DG 2 0) (DG 6 0))))))) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DL 6) (BP 3 (DN (SW 4345 1 0 3 0 [5,3,1,2,6,7,9])) (DR 6)))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 1199 0 2 0 0 [7,7,2,1,9,6])) (DG 4 1)))) (DG 0 0)) (DG 2 0)) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 6) (DF 1))) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 0) (SB (SW 772 3 2 0 0 [2,7,9,1])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10587 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])))
]
private theorem sl279_ok : checkNarSlice certNarTbl 21133 sl279 = true := rfl

private def sl280 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20450 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23476 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])))) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22488 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (BS 3 (DG 2 0) (DG 7 0))))))) (DL 0))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 4345 1 0 3 0 [6,3,1,2,7,8,9]))))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 0) (SB (SW 988 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11054 2 1 3 0 [1,6,7,0,4,3,5,2,9,8])))
]
private theorem sl280_ok : checkNarSlice certNarTbl 21134 sl280 = true := rfl

private def sl281 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 5 1)) (DG 2 0)) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22010 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 7 1)) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 0 3 0 0 [6,1,2,7,9])) (DR 7)) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (DF 7) (DF 1) (DF 9) (DF 1)) (DF 2) (DF 2) (SB (SW 11041 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 10288 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11045 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl281_ok : checkNarSlice certNarTbl 21135 sl281 = true := rfl

private def sl282 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22150 0 3 1 2 [2,0,1,8,9,3,5,4,7,6])) (DG 5 1)) (DG 2 0)) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 3 0 2 1 [8,9,2,1,0,7,6,5,3,4])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22010 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 7 1)) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 1 3 0 0 [6,4,5,7,9])) (DR 7)) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (DF 7) (DF 1) (DF 9) (DF 1)) (DF 2) (DF 2) (SB (SW 10992 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8949 2 1 3 0 [1,6,7,0,4,5,2,9,8])))
]
private theorem sl282_ok : checkNarSlice certNarTbl 21136 sl282 = true := rfl

private def sl283 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22163 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DG 6 1)) (DG 2 0)) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 6 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22000 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 6 1)) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 3 1 0 0 [6,9,8,5,4])) (DR 6)) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 9) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 2) (SB (SW 8867 2 1 0 0 [9,6,5,8,4,3,7,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8457 1 2 3 0 [0,4,1,5,6,2,8,9,7]))),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 6 0)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22480 0 3 1 2 [2,0,1,8,9,3,4,5,7,6])) (DG 4 1)) (DG 2 0)) (DG 6 0)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22008 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22034 0 3 1 2 [2,0,1,8,9,3,4,5,7,6])) (DG 7 1)) (DG 2 0))))))) (DL 0))) (DF 2) (DF 2) (SB (SW 8864 2 1 0 0 [9,7,6,5,8,4,3,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 6) (DF 0) (DF 4)) (DF 1) (SB (SW 1255 3 1 0 0 [7,7,9,8,6,4])) (DF 1) (DF 1) (DF 7) (DF 1) (DF 9) (DF 1)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10985 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])))
]
private theorem sl283_ok : checkNarSlice certNarTbl 21137 sl283 = true := rfl

private def sl284 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22163 3 0 1 2 [7,8,9,2,0,1,4,3,5,6])) (DG 4 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 9 0)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22010 0 3 1 2 [2,0,1,7,8,9,4,3,5,6])) (DG 9 0)) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 0 1 0 0 [5,1,0,6,3])) (DG 9 0)) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (DF 9) (DF 1) (DF 9) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (DF 2) (SB (SW 8456 1 2 0 0 [8,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8868 2 1 3 0 [1,5,6,0,3,4,2,9,7]))),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22164 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 4 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22008 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22034 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 7 1)) (DG 2 0))))))) (DL 0))) (DF 1) (SB (SW 4539 0 3 1 0 [5,1,2,7,8,9,3])) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 2) (DF 2) (SB (SW 8458 1 2 0 0 [9,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8455 1 2 3 0 [0,3,1,6,5,7,2,9,8])))
]
private theorem sl284_ok : checkNarSlice certNarTbl 21139 sl284 = true := rfl

private def sl285 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0)) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22179 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22010 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 3 0 0 [6,1,2,7,9]))) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (SB (SW 340 0 3 0 0 [6,2,7])) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11041 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (SB (SW 9963 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11038 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl285_ok : checkNarSlice certNarTbl 21141 sl285 = true := rfl

private def sl286 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22150 0 3 1 2 [2,0,1,8,9,3,5,4,7,6]))) (DG 2 0)) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22179 3 0 2 1 [8,9,2,1,0,7,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22010 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 1 3 0 0 [6,4,5,7,9]))) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10992 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8948 2 1 3 0 [1,6,7,0,4,5,2,9,8])))
]
private theorem sl286_ok : checkNarSlice certNarTbl 21142 sl286 = true := rfl

private def sl287 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22163 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0)) (DG 4 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22179 1 0 2 3 [3,4,0,1,2,5,6,8,7,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22010 3 0 1 2 [7,8,9,2,0,1,3,4,6,5]))) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 3 1 0 0 [6,9,8,5,4]))) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8867 2 1 0 0 [9,6,5,8,4,3,7,1,2]))) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8456 1 2 3 0 [0,4,1,5,6,2,8,9,7])))
]
private theorem sl287_ok : checkNarSlice certNarTbl 21143 sl287 = true := rfl

private def sl288 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 6 0)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22480 0 3 1 2 [2,0,1,8,9,3,4,5,7,6]))) (DG 2 0)) (DG 6 0)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22008 0 1 3 2 [0,2,1,3,4,8,9,5,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22034 0 3 1 2 [2,0,1,8,9,3,4,5,7,6]))) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1090 0 1 0 0 [5,1,0,6,3]))) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (SB (SW 340 0 3 0 0 [5,2,7])) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8864 2 1 0 0 [9,7,6,5,8,4,3,1,2]))) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 6) (DF 0) (DF 6)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10983 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])))
]
private theorem sl288_ok : checkNarSlice certNarTbl 21144 sl288 = true := rfl

theorem nar_part49_ok : ∀ i, 20743 ≤ i → i < 21145 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 20948
  · 
    by_cases h1 : i < 20849
    · 
      by_cases h2 : i < 20793
      · 
        by_cases h3 : i < 20772
        · 
          by_cases h4 : i < 20757
          · 
            by_cases h5 : i < 20751
            · 
              by_cases h6 : i < 20747
              · 
                by_cases h7 : i < 20745
                · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 20745; omega)
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 20747; omega)
              · 
                by_cases h8 : i < 20749
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 20749; omega)
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 20751; omega)
            · 
              by_cases h9 : i < 20753
              · 
                by_cases h10 : i < 20752
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 20752; omega)
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 20753; omega)
              · 
                by_cases h11 : i < 20755
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 20755; omega)
                · 
                  by_cases h12 : i < 20756
                  · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 20756; omega)
                  · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 20757; omega)
          · 
            by_cases h13 : i < 20765
            · 
              by_cases h14 : i < 20761
              · 
                by_cases h15 : i < 20759
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 20759; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 20761; omega)
              · 
                by_cases h16 : i < 20763
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 20763; omega)
                · 
                  by_cases h17 : i < 20764
                  · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 20764; omega)
                  · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 20765; omega)
            · 
              by_cases h18 : i < 20768
              · 
                by_cases h19 : i < 20766
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 20766; omega)
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 20768; omega)
              · 
                by_cases h20 : i < 20769
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 20769; omega)
                · 
                  by_cases h21 : i < 20770
                  · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 20770; omega)
                  · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 20772; omega)
        · 
          by_cases h22 : i < 20782
          · 
            by_cases h23 : i < 20777
            · 
              by_cases h24 : i < 20774
              · 
                by_cases h25 : i < 20773
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 20773; omega)
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 20774; omega)
              · 
                by_cases h26 : i < 20775
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 20775; omega)
                · 
                  by_cases h27 : i < 20776
                  · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 20776; omega)
                  · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 20777; omega)
            · 
              by_cases h28 : i < 20779
              · 
                by_cases h29 : i < 20778
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 20778; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 20779; omega)
              · 
                by_cases h30 : i < 20780
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 20780; omega)
                · 
                  by_cases h31 : i < 20781
                  · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 20781; omega)
                  · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 20782; omega)
          · 
            by_cases h32 : i < 20787
            · 
              by_cases h33 : i < 20784
              · 
                by_cases h34 : i < 20783
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 20783; omega)
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 20784; omega)
              · 
                by_cases h35 : i < 20785
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 20785; omega)
                · 
                  by_cases h36 : i < 20786
                  · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 20786; omega)
                  · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 20787; omega)
            · 
              by_cases h37 : i < 20789
              · 
                by_cases h38 : i < 20788
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 20788; omega)
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 20789; omega)
              · 
                by_cases h39 : i < 20790
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 20790; omega)
                · 
                  by_cases h40 : i < 20791
                  · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 20791; omega)
                  · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 20793; omega)
      · 
        by_cases h41 : i < 20821
        · 
          by_cases h42 : i < 20806
          · 
            by_cases h43 : i < 20799
            · 
              by_cases h44 : i < 20797
              · 
                by_cases h45 : i < 20795
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 20795; omega)
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 20797; omega)
              · 
                by_cases h46 : i < 20798
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 20798; omega)
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 20799; omega)
            · 
              by_cases h47 : i < 20801
              · 
                by_cases h48 : i < 20800
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 20800; omega)
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 20801; omega)
              · 
                by_cases h49 : i < 20802
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 20802; omega)
                · 
                  by_cases h50 : i < 20804
                  · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 20804; omega)
                  · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 20806; omega)
          · 
            by_cases h51 : i < 20813
            · 
              by_cases h52 : i < 20810
              · 
                by_cases h53 : i < 20808
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 20808; omega)
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 20810; omega)
              · 
                by_cases h54 : i < 20811
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 20811; omega)
                · 
                  by_cases h55 : i < 20812
                  · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 20812; omega)
                  · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 20813; omega)
            · 
              by_cases h56 : i < 20816
              · 
                by_cases h57 : i < 20814
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 20814; omega)
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 20816; omega)
              · 
                by_cases h58 : i < 20818
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 20818; omega)
                · 
                  by_cases h59 : i < 20820
                  · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 20820; omega)
                  · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 20821; omega)
        · 
          by_cases h60 : i < 20834
          · 
            by_cases h61 : i < 20829
            · 
              by_cases h62 : i < 20824
              · 
                by_cases h63 : i < 20822
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 20822; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 20824; omega)
              · 
                by_cases h64 : i < 20826
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 20826; omega)
                · 
                  by_cases h65 : i < 20828
                  · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 20828; omega)
                  · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 20829; omega)
            · 
              by_cases h66 : i < 20831
              · 
                by_cases h67 : i < 20830
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 20830; omega)
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 20831; omega)
              · 
                by_cases h68 : i < 20832
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 20832; omega)
                · 
                  by_cases h69 : i < 20833
                  · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 20833; omega)
                  · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 20834; omega)
          · 
            by_cases h70 : i < 20839
            · 
              by_cases h71 : i < 20836
              · 
                by_cases h72 : i < 20835
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 20835; omega)
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 20836; omega)
              · 
                by_cases h73 : i < 20837
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 20837; omega)
                · 
                  by_cases h74 : i < 20838
                  · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 20838; omega)
                  · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 20839; omega)
            · 
              by_cases h75 : i < 20843
              · 
                by_cases h76 : i < 20841
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 20841; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 20843; omega)
              · 
                by_cases h77 : i < 20845
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 20845; omega)
                · 
                  by_cases h78 : i < 20847
                  · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 20847; omega)
                  · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 20849; omega)
    · 
      by_cases h79 : i < 20902
      · 
        by_cases h80 : i < 20872
        · 
          by_cases h81 : i < 20860
          · 
            by_cases h82 : i < 20854
            · 
              by_cases h83 : i < 20852
              · 
                by_cases h84 : i < 20851
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 20851; omega)
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 20852; omega)
              · 
                by_cases h85 : i < 20853
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 20853; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 20854; omega)
            · 
              by_cases h86 : i < 20857
              · 
                by_cases h87 : i < 20855
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 20855; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 20857; omega)
              · 
                by_cases h88 : i < 20858
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 20858; omega)
                · 
                  by_cases h89 : i < 20859
                  · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 20859; omega)
                  · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 20860; omega)
          · 
            by_cases h90 : i < 20867
            · 
              by_cases h91 : i < 20863
              · 
                by_cases h92 : i < 20861
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 20861; omega)
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 20863; omega)
              · 
                by_cases h93 : i < 20865
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 20865; omega)
                · 
                  by_cases h94 : i < 20866
                  · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 20866; omega)
                  · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 20867; omega)
            · 
              by_cases h95 : i < 20869
              · 
                by_cases h96 : i < 20868
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 20868; omega)
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 20869; omega)
              · 
                by_cases h97 : i < 20870
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 20870; omega)
                · 
                  by_cases h98 : i < 20871
                  · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 20871; omega)
                  · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 20872; omega)
        · 
          by_cases h99 : i < 20887
          · 
            by_cases h100 : i < 20877
            · 
              by_cases h101 : i < 20874
              · 
                by_cases h102 : i < 20873
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 20873; omega)
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 20874; omega)
              · 
                by_cases h103 : i < 20875
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 20875; omega)
                · 
                  by_cases h104 : i < 20876
                  · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 20876; omega)
                  · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 20877; omega)
            · 
              by_cases h105 : i < 20881
              · 
                by_cases h106 : i < 20879
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 20879; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 20881; omega)
              · 
                by_cases h107 : i < 20883
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 20883; omega)
                · 
                  by_cases h108 : i < 20885
                  · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 20885; omega)
                  · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 20887; omega)
          · 
            by_cases h109 : i < 20895
            · 
              by_cases h110 : i < 20890
              · 
                by_cases h111 : i < 20889
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 20889; omega)
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 20890; omega)
              · 
                by_cases h112 : i < 20892
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 20892; omega)
                · 
                  by_cases h113 : i < 20893
                  · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 20893; omega)
                  · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 20895; omega)
            · 
              by_cases h114 : i < 20898
              · 
                by_cases h115 : i < 20896
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 20896; omega)
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 20898; omega)
              · 
                by_cases h116 : i < 20899
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 20899; omega)
                · 
                  by_cases h117 : i < 20901
                  · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 20901; omega)
                  · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 20902; omega)
      · 
        by_cases h118 : i < 20921
        · 
          by_cases h119 : i < 20911
          · 
            by_cases h120 : i < 20906
            · 
              by_cases h121 : i < 20904
              · 
                by_cases h122 : i < 20903
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 20903; omega)
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 20904; omega)
              · 
                by_cases h123 : i < 20905
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 20905; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 20906; omega)
            · 
              by_cases h124 : i < 20908
              · 
                by_cases h125 : i < 20907
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 20907; omega)
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 20908; omega)
              · 
                by_cases h126 : i < 20909
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 20909; omega)
                · 
                  by_cases h127 : i < 20910
                  · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 20910; omega)
                  · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 20911; omega)
          · 
            by_cases h128 : i < 20916
            · 
              by_cases h129 : i < 20913
              · 
                by_cases h130 : i < 20912
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 20912; omega)
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 20913; omega)
              · 
                by_cases h131 : i < 20914
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 20914; omega)
                · 
                  by_cases h132 : i < 20915
                  · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 20915; omega)
                  · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 20916; omega)
            · 
              by_cases h133 : i < 20918
              · 
                by_cases h134 : i < 20917
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 20917; omega)
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 20918; omega)
              · 
                by_cases h135 : i < 20919
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 20919; omega)
                · 
                  by_cases h136 : i < 20920
                  · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 20920; omega)
                  · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 20921; omega)
        · 
          by_cases h137 : i < 20937
          · 
            by_cases h138 : i < 20930
            · 
              by_cases h139 : i < 20924
              · 
                by_cases h140 : i < 20922
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 20922; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 20924; omega)
              · 
                by_cases h141 : i < 20926
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 20926; omega)
                · 
                  by_cases h142 : i < 20928
                  · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 20928; omega)
                  · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 20930; omega)
            · 
              by_cases h143 : i < 20934
              · 
                by_cases h144 : i < 20932
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 20932; omega)
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 20934; omega)
              · 
                by_cases h145 : i < 20935
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 20935; omega)
                · 
                  by_cases h146 : i < 20936
                  · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 20936; omega)
                  · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 20937; omega)
          · 
            by_cases h147 : i < 20943
            · 
              by_cases h148 : i < 20939
              · 
                by_cases h149 : i < 20938
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 20938; omega)
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 20939; omega)
              · 
                by_cases h150 : i < 20940
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 20940; omega)
                · 
                  by_cases h151 : i < 20941
                  · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 20941; omega)
                  · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 20943; omega)
            · 
              by_cases h152 : i < 20945
              · 
                by_cases h153 : i < 20944
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 20944; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 20945; omega)
              · 
                by_cases h154 : i < 20946
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 20946; omega)
                · 
                  by_cases h155 : i < 20947
                  · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 20947; omega)
                  · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 20948; omega)
  · 
    by_cases h156 : i < 21061
    · 
      by_cases h157 : i < 20997
      · 
        by_cases h158 : i < 20970
        · 
          by_cases h159 : i < 20957
          · 
            by_cases h160 : i < 20952
            · 
              by_cases h161 : i < 20950
              · 
                by_cases h162 : i < 20949
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 20949; omega)
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 20950; omega)
              · 
                by_cases h163 : i < 20951
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 20951; omega)
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 20952; omega)
            · 
              by_cases h164 : i < 20954
              · 
                by_cases h165 : i < 20953
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 20953; omega)
                · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 20954; omega)
              · 
                by_cases h166 : i < 20955
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 20955; omega)
                · 
                  by_cases h167 : i < 20956
                  · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 20956; omega)
                  · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 20957; omega)
          · 
            by_cases h168 : i < 20962
            · 
              by_cases h169 : i < 20959
              · 
                by_cases h170 : i < 20958
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 20958; omega)
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 20959; omega)
              · 
                by_cases h171 : i < 20960
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 20960; omega)
                · 
                  by_cases h172 : i < 20961
                  · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 20961; omega)
                  · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 20962; omega)
            · 
              by_cases h173 : i < 20964
              · 
                by_cases h174 : i < 20963
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 20963; omega)
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 20964; omega)
              · 
                by_cases h175 : i < 20966
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 20966; omega)
                · 
                  by_cases h176 : i < 20968
                  · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 20968; omega)
                  · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 20970; omega)
        · 
          by_cases h177 : i < 20985
          · 
            by_cases h178 : i < 20980
            · 
              by_cases h179 : i < 20974
              · 
                by_cases h180 : i < 20972
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 20972; omega)
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 20974; omega)
              · 
                by_cases h181 : i < 20976
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 20976; omega)
                · 
                  by_cases h182 : i < 20978
                  · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 20978; omega)
                  · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 20980; omega)
            · 
              by_cases h183 : i < 20982
              · 
                by_cases h184 : i < 20981
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 20981; omega)
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 20982; omega)
              · 
                by_cases h185 : i < 20983
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 20983; omega)
                · 
                  by_cases h186 : i < 20984
                  · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 20984; omega)
                  · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 20985; omega)
          · 
            by_cases h187 : i < 20991
            · 
              by_cases h188 : i < 20988
              · 
                by_cases h189 : i < 20986
                · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 20986; omega)
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 20988; omega)
              · 
                by_cases h190 : i < 20989
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 20989; omega)
                · 
                  by_cases h191 : i < 20990
                  · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 20990; omega)
                  · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 20991; omega)
            · 
              by_cases h192 : i < 20993
              · 
                by_cases h193 : i < 20992
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 20992; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 20993; omega)
              · 
                by_cases h194 : i < 20994
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 20994; omega)
                · 
                  by_cases h195 : i < 20995
                  · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 20995; omega)
                  · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 20997; omega)
      · 
        by_cases h196 : i < 21035
        · 
          by_cases h197 : i < 21015
          · 
            by_cases h198 : i < 21005
            · 
              by_cases h199 : i < 21001
              · 
                by_cases h200 : i < 20999
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 20999; omega)
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 21001; omega)
              · 
                by_cases h201 : i < 21003
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 21003; omega)
                · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 21005; omega)
            · 
              by_cases h202 : i < 21009
              · 
                by_cases h203 : i < 21007
                · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 21007; omega)
                · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 21009; omega)
              · 
                by_cases h204 : i < 21011
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 21011; omega)
                · 
                  by_cases h205 : i < 21013
                  · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 21013; omega)
                  · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 21015; omega)
          · 
            by_cases h206 : i < 21025
            · 
              by_cases h207 : i < 21019
              · 
                by_cases h208 : i < 21017
                · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 21017; omega)
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 21019; omega)
              · 
                by_cases h209 : i < 21021
                · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 21021; omega)
                · 
                  by_cases h210 : i < 21023
                  · exact nar_step_of_checkSlice sl207_ok i (by omega) (by change i < 21023; omega)
                  · exact nar_step_of_checkSlice sl208_ok i (by omega) (by change i < 21025; omega)
            · 
              by_cases h211 : i < 21029
              · 
                by_cases h212 : i < 21027
                · exact nar_step_of_checkSlice sl209_ok i (by omega) (by change i < 21027; omega)
                · exact nar_step_of_checkSlice sl210_ok i (by omega) (by change i < 21029; omega)
              · 
                by_cases h213 : i < 21031
                · exact nar_step_of_checkSlice sl211_ok i (by omega) (by change i < 21031; omega)
                · 
                  by_cases h214 : i < 21033
                  · exact nar_step_of_checkSlice sl212_ok i (by omega) (by change i < 21033; omega)
                  · exact nar_step_of_checkSlice sl213_ok i (by omega) (by change i < 21035; omega)
        · 
          by_cases h215 : i < 21047
          · 
            by_cases h216 : i < 21042
            · 
              by_cases h217 : i < 21037
              · 
                by_cases h218 : i < 21036
                · exact nar_step_of_checkSlice sl214_ok i (by omega) (by change i < 21036; omega)
                · exact nar_step_of_checkSlice sl215_ok i (by omega) (by change i < 21037; omega)
              · 
                by_cases h219 : i < 21038
                · exact nar_step_of_checkSlice sl216_ok i (by omega) (by change i < 21038; omega)
                · 
                  by_cases h220 : i < 21040
                  · exact nar_step_of_checkSlice sl217_ok i (by omega) (by change i < 21040; omega)
                  · exact nar_step_of_checkSlice sl218_ok i (by omega) (by change i < 21042; omega)
            · 
              by_cases h221 : i < 21044
              · 
                by_cases h222 : i < 21043
                · exact nar_step_of_checkSlice sl219_ok i (by omega) (by change i < 21043; omega)
                · exact nar_step_of_checkSlice sl220_ok i (by omega) (by change i < 21044; omega)
              · 
                by_cases h223 : i < 21045
                · exact nar_step_of_checkSlice sl221_ok i (by omega) (by change i < 21045; omega)
                · 
                  by_cases h224 : i < 21046
                  · exact nar_step_of_checkSlice sl222_ok i (by omega) (by change i < 21046; omega)
                  · exact nar_step_of_checkSlice sl223_ok i (by omega) (by change i < 21047; omega)
          · 
            by_cases h225 : i < 21053
            · 
              by_cases h226 : i < 21049
              · 
                by_cases h227 : i < 21048
                · exact nar_step_of_checkSlice sl224_ok i (by omega) (by change i < 21048; omega)
                · exact nar_step_of_checkSlice sl225_ok i (by omega) (by change i < 21049; omega)
              · 
                by_cases h228 : i < 21050
                · exact nar_step_of_checkSlice sl226_ok i (by omega) (by change i < 21050; omega)
                · 
                  by_cases h229 : i < 21051
                  · exact nar_step_of_checkSlice sl227_ok i (by omega) (by change i < 21051; omega)
                  · exact nar_step_of_checkSlice sl228_ok i (by omega) (by change i < 21053; omega)
            · 
              by_cases h230 : i < 21057
              · 
                by_cases h231 : i < 21055
                · exact nar_step_of_checkSlice sl229_ok i (by omega) (by change i < 21055; omega)
                · exact nar_step_of_checkSlice sl230_ok i (by omega) (by change i < 21057; omega)
              · 
                by_cases h232 : i < 21058
                · exact nar_step_of_checkSlice sl231_ok i (by omega) (by change i < 21058; omega)
                · 
                  by_cases h233 : i < 21059
                  · exact nar_step_of_checkSlice sl232_ok i (by omega) (by change i < 21059; omega)
                  · exact nar_step_of_checkSlice sl233_ok i (by omega) (by change i < 21061; omega)
    · 
      by_cases h234 : i < 21103
      · 
        by_cases h235 : i < 21083
        · 
          by_cases h236 : i < 21073
          · 
            by_cases h237 : i < 21068
            · 
              by_cases h238 : i < 21064
              · 
                by_cases h239 : i < 21062
                · exact nar_step_of_checkSlice sl234_ok i (by omega) (by change i < 21062; omega)
                · exact nar_step_of_checkSlice sl235_ok i (by omega) (by change i < 21064; omega)
              · 
                by_cases h240 : i < 21066
                · exact nar_step_of_checkSlice sl236_ok i (by omega) (by change i < 21066; omega)
                · exact nar_step_of_checkSlice sl237_ok i (by omega) (by change i < 21068; omega)
            · 
              by_cases h241 : i < 21070
              · 
                by_cases h242 : i < 21069
                · exact nar_step_of_checkSlice sl238_ok i (by omega) (by change i < 21069; omega)
                · exact (by omega : 21069 = i) ▸ st_21069_ok
              · 
                by_cases h243 : i < 21071
                · exact nar_step_of_checkSlice sl239_ok i (by omega) (by change i < 21071; omega)
                · 
                  by_cases h244 : i < 21072
                  · exact nar_step_of_checkSlice sl240_ok i (by omega) (by change i < 21072; omega)
                  · exact nar_step_of_checkSlice sl241_ok i (by omega) (by change i < 21073; omega)
          · 
            by_cases h245 : i < 21078
            · 
              by_cases h246 : i < 21075
              · 
                by_cases h247 : i < 21074
                · exact (by omega : 21073 = i) ▸ st_21073_ok
                · exact (by omega : 21074 = i) ▸ st_21074_ok
              · 
                by_cases h248 : i < 21076
                · exact (by omega : 21075 = i) ▸ st_21075_ok
                · 
                  by_cases h249 : i < 21077
                  · exact (by omega : 21076 = i) ▸ st_21076_ok
                  · exact (by omega : 21077 = i) ▸ st_21077_ok
            · 
              by_cases h250 : i < 21080
              · 
                by_cases h251 : i < 21079
                · exact (by omega : 21078 = i) ▸ st_21078_ok
                · exact (by omega : 21079 = i) ▸ st_21079_ok
              · 
                by_cases h252 : i < 21081
                · exact (by omega : 21080 = i) ▸ st_21080_ok
                · 
                  by_cases h253 : i < 21082
                  · exact nar_step_of_checkSlice sl242_ok i (by omega) (by change i < 21082; omega)
                  · exact nar_step_of_checkSlice sl243_ok i (by omega) (by change i < 21083; omega)
        · 
          by_cases h254 : i < 21093
          · 
            by_cases h255 : i < 21088
            · 
              by_cases h256 : i < 21085
              · 
                by_cases h257 : i < 21084
                · exact (by omega : 21083 = i) ▸ st_21083_ok
                · exact (by omega : 21084 = i) ▸ st_21084_ok
              · 
                by_cases h258 : i < 21086
                · exact (by omega : 21085 = i) ▸ st_21085_ok
                · 
                  by_cases h259 : i < 21087
                  · exact nar_step_of_checkSlice sl244_ok i (by omega) (by change i < 21087; omega)
                  · exact nar_step_of_checkSlice sl245_ok i (by omega) (by change i < 21088; omega)
            · 
              by_cases h260 : i < 21090
              · 
                by_cases h261 : i < 21089
                · exact nar_step_of_checkSlice sl246_ok i (by omega) (by change i < 21089; omega)
                · exact nar_step_of_checkSlice sl247_ok i (by omega) (by change i < 21090; omega)
              · 
                by_cases h262 : i < 21091
                · exact nar_step_of_checkSlice sl248_ok i (by omega) (by change i < 21091; omega)
                · 
                  by_cases h263 : i < 21092
                  · exact nar_step_of_checkSlice sl249_ok i (by omega) (by change i < 21092; omega)
                  · exact nar_step_of_checkSlice sl250_ok i (by omega) (by change i < 21093; omega)
          · 
            by_cases h264 : i < 21098
            · 
              by_cases h265 : i < 21095
              · 
                by_cases h266 : i < 21094
                · exact nar_step_of_checkSlice sl251_ok i (by omega) (by change i < 21094; omega)
                · exact nar_step_of_checkSlice sl252_ok i (by omega) (by change i < 21095; omega)
              · 
                by_cases h267 : i < 21096
                · exact nar_step_of_checkSlice sl253_ok i (by omega) (by change i < 21096; omega)
                · 
                  by_cases h268 : i < 21097
                  · exact nar_step_of_checkSlice sl254_ok i (by omega) (by change i < 21097; omega)
                  · exact nar_step_of_checkSlice sl255_ok i (by omega) (by change i < 21098; omega)
            · 
              by_cases h269 : i < 21100
              · 
                by_cases h270 : i < 21099
                · exact nar_step_of_checkSlice sl256_ok i (by omega) (by change i < 21099; omega)
                · exact nar_step_of_checkSlice sl257_ok i (by omega) (by change i < 21100; omega)
              · 
                by_cases h271 : i < 21101
                · exact nar_step_of_checkSlice sl258_ok i (by omega) (by change i < 21101; omega)
                · 
                  by_cases h272 : i < 21102
                  · exact nar_step_of_checkSlice sl259_ok i (by omega) (by change i < 21102; omega)
                  · exact nar_step_of_checkSlice sl260_ok i (by omega) (by change i < 21103; omega)
      · 
        by_cases h273 : i < 21123
        · 
          by_cases h274 : i < 21113
          · 
            by_cases h275 : i < 21108
            · 
              by_cases h276 : i < 21105
              · 
                by_cases h277 : i < 21104
                · exact nar_step_of_checkSlice sl261_ok i (by omega) (by change i < 21104; omega)
                · exact nar_step_of_checkSlice sl262_ok i (by omega) (by change i < 21105; omega)
              · 
                by_cases h278 : i < 21106
                · exact nar_step_of_checkSlice sl263_ok i (by omega) (by change i < 21106; omega)
                · 
                  by_cases h279 : i < 21107
                  · exact nar_step_of_checkSlice sl264_ok i (by omega) (by change i < 21107; omega)
                  · exact nar_step_of_checkSlice sl265_ok i (by omega) (by change i < 21108; omega)
            · 
              by_cases h280 : i < 21110
              · 
                by_cases h281 : i < 21109
                · exact nar_step_of_checkSlice sl266_ok i (by omega) (by change i < 21109; omega)
                · exact nar_step_of_checkSlice sl267_ok i (by omega) (by change i < 21110; omega)
              · 
                by_cases h282 : i < 21111
                · exact nar_step_of_checkSlice sl268_ok i (by omega) (by change i < 21111; omega)
                · 
                  by_cases h283 : i < 21112
                  · exact nar_step_of_checkSlice sl269_ok i (by omega) (by change i < 21112; omega)
                  · exact (by omega : 21112 = i) ▸ st_21112_ok
          · 
            by_cases h284 : i < 21118
            · 
              by_cases h285 : i < 21115
              · 
                by_cases h286 : i < 21114
                · exact (by omega : 21113 = i) ▸ st_21113_ok
                · exact (by omega : 21114 = i) ▸ st_21114_ok
              · 
                by_cases h287 : i < 21116
                · exact (by omega : 21115 = i) ▸ st_21115_ok
                · 
                  by_cases h288 : i < 21117
                  · exact nar_step_of_checkSlice sl270_ok i (by omega) (by change i < 21117; omega)
                  · exact (by omega : 21117 = i) ▸ st_21117_ok
            · 
              by_cases h289 : i < 21120
              · 
                by_cases h290 : i < 21119
                · exact (by omega : 21118 = i) ▸ st_21118_ok
                · exact (by omega : 21119 = i) ▸ st_21119_ok
              · 
                by_cases h291 : i < 21121
                · exact (by omega : 21120 = i) ▸ st_21120_ok
                · 
                  by_cases h292 : i < 21122
                  · exact (by omega : 21121 = i) ▸ st_21121_ok
                  · exact (by omega : 21122 = i) ▸ st_21122_ok
        · 
          by_cases h293 : i < 21133
          · 
            by_cases h294 : i < 21128
            · 
              by_cases h295 : i < 21125
              · 
                by_cases h296 : i < 21124
                · exact (by omega : 21123 = i) ▸ st_21123_ok
                · exact nar_step_of_checkSlice sl271_ok i (by omega) (by change i < 21125; omega)
              · 
                by_cases h297 : i < 21126
                · exact nar_step_of_checkSlice sl272_ok i (by omega) (by change i < 21126; omega)
                · 
                  by_cases h298 : i < 21127
                  · exact nar_step_of_checkSlice sl273_ok i (by omega) (by change i < 21127; omega)
                  · exact nar_step_of_checkSlice sl274_ok i (by omega) (by change i < 21128; omega)
            · 
              by_cases h299 : i < 21130
              · 
                by_cases h300 : i < 21129
                · exact (by omega : 21128 = i) ▸ st_21128_ok
                · exact nar_step_of_checkSlice sl275_ok i (by omega) (by change i < 21130; omega)
              · 
                by_cases h301 : i < 21131
                · exact nar_step_of_checkSlice sl276_ok i (by omega) (by change i < 21131; omega)
                · 
                  by_cases h302 : i < 21132
                  · exact nar_step_of_checkSlice sl277_ok i (by omega) (by change i < 21132; omega)
                  · exact nar_step_of_checkSlice sl278_ok i (by omega) (by change i < 21133; omega)
          · 
            by_cases h303 : i < 21139
            · 
              by_cases h304 : i < 21135
              · 
                by_cases h305 : i < 21134
                · exact nar_step_of_checkSlice sl279_ok i (by omega) (by change i < 21134; omega)
                · exact nar_step_of_checkSlice sl280_ok i (by omega) (by change i < 21135; omega)
              · 
                by_cases h306 : i < 21136
                · exact nar_step_of_checkSlice sl281_ok i (by omega) (by change i < 21136; omega)
                · 
                  by_cases h307 : i < 21137
                  · exact nar_step_of_checkSlice sl282_ok i (by omega) (by change i < 21137; omega)
                  · exact nar_step_of_checkSlice sl283_ok i (by omega) (by change i < 21139; omega)
            · 
              by_cases h308 : i < 21142
              · 
                by_cases h309 : i < 21141
                · exact nar_step_of_checkSlice sl284_ok i (by omega) (by change i < 21141; omega)
                · exact nar_step_of_checkSlice sl285_ok i (by omega) (by change i < 21142; omega)
              · 
                by_cases h310 : i < 21143
                · exact nar_step_of_checkSlice sl286_ok i (by omega) (by change i < 21143; omega)
                · 
                  by_cases h311 : i < 21144
                  · exact nar_step_of_checkSlice sl287_ok i (by omega) (by change i < 21144; omega)
                  · exact nar_step_of_checkSlice sl288_ok i (by omega) (by change i < 21145; omega)

end NarP49

end XYXAvoid
