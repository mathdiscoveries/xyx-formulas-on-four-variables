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
# Shared Narayana Library Verification Part 50 (states 21145..21607)
-/

@[expose] public section

namespace XYXAvoid

section NarP50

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
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22477 0 3 1 2 [2,0,1,8,9,4,3,5,7,6]))) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22033 0 1 3 2 [0,2,1,4,3,8,9,5,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22034 0 1 3 2 [0,2,1,4,3,8,9,5,6,7]))) (DG 2 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1090 0 3 0 0 [5,1,2,7,8]))) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1) (SB (SW 340 0 3 0 0 [5,2,7])) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 8458 1 2 0 0 [9,3,6,7,5,8,0,1,2]))) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10897 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])))
]
private theorem sl0_ok : checkNarSlice certNarTbl 21145 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20465 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23477 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22177 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 6 1))) (BS 3 (DG 4 0) (DG 6 0))))))) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 5772 0 1 3 0 [5,1,0,3,4,6,7,9])) (DG 4 1)))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5683 1 0 2 0 [8,4,2,7,0,1,9,6])) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 8116 2 0 1 0 [9,6,5,7,1,0,8,2,4])) (DG 3 1)))) (BP 1 (DG 0 1) (DG 4 0)))) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 6) (DF 1))) (DF 4)) (DF 1) (DF 0) (SB (SW 4623 3 1 2 0 [7,8,9,4,2,3,5])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11034 2 3 1 0 [1,5,6,9,7,8,0,3,4,2]))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl1_ok : checkNarSlice certNarTbl 21146 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22165 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1)) (DG 4 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22000 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0))))))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 3 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 3 0 0 0 [6,9,7,5,1])) (DR 6)) (DG 4 0))))) (DL 0)))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 9) (DF 1)) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11048 2 3 1 0 [1,5,6,9,7,8,0,3,4,2]))) (DF 4) (DF 4) (SB (SW 11038 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 10073 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl2_ok : checkNarSlice certNarTbl 21147 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20461 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23480 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 5 0)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (BS 3 (DG 3 0) (DG 6 0))))))) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DN (SW 5683 1 0 2 0 [8,3,2,7,0,1,9,6])) (DG 5 0)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 8116 2 0 1 0 [9,6,4,7,1,0,8,2,3])) (DG 5 0)))) (BP 1 (DG 0 1) (DG 3 0)))) (DL 0)))) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 4351 1 3 0 0 [5,3,6,9,7,4,1])) (DG 3 1)))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3))) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (SB (SW 3914 1 3 2 0 [0,2,3,8,7,9,1])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10589 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])))
]
private theorem sl3_ok : checkNarSlice certNarTbl 21148 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 7 1) (DG 3 0)) (DG 5 0)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22166 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 5 0)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22033 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 6 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 22034 3 0 1 2 [7,8,9,0,1,3,2,6,4,5])) (DG 6 1)) (DG 3 0))))))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 5) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8865 2 1 3 0 [1,4,5,6,0,2,3,9,7]))) (DF 3) (DF 3) (SB (SW 10983 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (SB (SW 1255 3 1 0 0 [6,6,9,8,5,3])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 9) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7])) (DG 5 1)) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22179 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 7 1)) (DG 2 0))))))) (DL 0))) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 0 3 0 0 [6,1,2,7,9])) (DR 7)) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (SB (SW 11173 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 10289 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11176 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl4_ok : checkNarSlice certNarTbl 21149 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20465 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23477 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22177 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 6 1)))))))) (DL 0))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 5683 1 0 2 0 [8,4,2,7,0,1,9,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 8116 2 0 1 0 [9,6,5,7,1,0,8,2,4]))))) (BP 1 (DG 0 1) (DG 4 0)))) (DL 0)))) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 1) (DF 0) (SB (SW 4622 3 1 2 0 [7,8,9,4,2,3,5])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11170 2 3 1 0 [1,5,6,9,7,8,0,3,4,2]))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl5_ok : checkNarSlice certNarTbl 21151 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22165 3 0 1 2 [7,8,9,0,1,4,2,3,6,5])) (DG 4 1)) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22179 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0))))))) (DL 0))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 3 0)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 3 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 3 0 0 0 [6,9,7,5,1])) (DR 6)) (DG 4 0))))) (DL 0)))) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11177 2 3 1 0 [1,5,6,9,7,8,0,3,4,2]))) (DF 4) (DF 4) (SB (SW 11172 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 9967 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl6_ok : checkNarSlice certNarTbl 21152 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5])) (DG 5 1)) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 22001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DN (SW 22109 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 10876 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 8) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11076 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 10944 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))))) (DL 0))))) (DF 1) (DF 1) (SB (SW 11232 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11076 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DN (SW 10944 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))) (SB (SW 10077 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (SB (SW 11215 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 4)) (SB (SW 10844 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11196 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))
]
private theorem sl7_ok : checkNarSlice certNarTbl 21153 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 3 0 2 1 [7,9,8,2,1,0,6,5,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 3 2 1 [2,1,0,7,9,8,6,5,3,4])) (DN (SW 22005 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22001 0 3 1 2 [2,0,1,7,8,9,3,4,6,5])) (DN (SW 22108 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11194 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10938 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DN (SW 10951 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))))) (DL 0))))) (DF 2) (DF 2) (SB (SW 10899 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 8) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10936 0 2 1 0 [7,2,1,0,9,6,5,8,3,4])) (DN (SW 10942 0 1 2 0 [7,2,0,1,8,3,4,9,5,6]))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))) (SB (SW 10078 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (SB (SW 11217 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 4)) (SB (SW 10846 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10885 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])))
]
private theorem sl8_ok : checkNarSlice certNarTbl 21154 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21997 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DN (SW 22001 2 0 1 3 [5,6,7,1,0,2,3,4,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22005 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DN (SW 22110 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 11198 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DL 9) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11076 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DN (SW 10943 0 1 2 0 [8,2,0,1,9,4,3,5,6,7]))) (DG 1 0))))) (DL 0))))) (DF 1) (DF 1) (SB (SW 10886 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10936 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DN (SW 10937 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)))) (SB (SW 10363 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 0) (DF 0) (DF 3) (DF 0) (SB (SW 11212 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 0) (DF 3)) (SB (SW 10855 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10901 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])))
]
private theorem sl9_ok : checkNarSlice certNarTbl 21155 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11233 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10938 0 3 1 0 [6,1,2,0,7,9,8,3,5,4]))) (DG 2 0))))) (DL 0))))) (SB (SW 10839 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10876 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (SB (SW 10079 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (SB (SW 11358 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 4)) (SB (SW 10836 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11192 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))
]
private theorem sl10_ok : checkNarSlice certNarTbl 21156 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22027 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 10874 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10938 1 3 0 0 [6,4,5,3,7,9,8,0,2,1]))) (DG 2 0))))) (DL 0))))) (SB (SW 11210 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11232 0 1 2 0 [8,2,0,1,3,5,4,9,6,7]))) (SB (SW 10080 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (SB (SW 11356 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0) (DF 4)) (SB (SW 10837 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11193 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])))
]
private theorem sl11_ok : checkNarSlice certNarTbl 21157 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 3 2 1 [2,1,0,7,9,8,6,5,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22001 0 3 1 2 [2,0,1,7,8,9,3,4,6,5]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11195 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10938 3 1 0 0 [6,9,8,7,5,4,3,2,0,1]))) (DG 2 0))))) (DL 0))))) (SB (SW 10081 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (SB (SW 11357 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 4)) (SB (SW 10853 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10899 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (SB (SW 10847 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10886 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])))
]
private theorem sl12_ok : checkNarSlice certNarTbl 21158 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 2 0 3 1 [5,7,6,1,2,0,9,8,3,4]))) (DG 2 0)) (DG 6 0)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 2 3 1 [1,2,0,5,7,6,9,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 0 1 3 2 [0,2,1,3,4,8,9,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 10898 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10936 0 3 1 0 [5,1,2,0,7,9,8,6,3,4]))) (DG 2 0))))) (DL 0))))) (SB (SW 10842 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11194 1 0 2 0 [8,4,3,0,2,1,9,6,5,7]))) (SB (SW 10082 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 0) (DF 6) (DF 0) (SB (SW 11226 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 6)) (SB (SW 10840 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10879 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])))
]
private theorem sl13_ok : checkNarSlice certNarTbl 21159 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22026 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0)) (DG 3 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21997 0 2 1 3 [1,0,2,5,6,7,3,4,8,9]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 22005 0 3 1 2 [2,0,1,8,9,4,3,5,7,6]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 10880 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10936 0 1 3 0 [5,1,0,2,6,3,4,7,8,9]))) (DG 2 0))))) (DL 0))))) (SB (SW 10850 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11198 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (SB (SW 9990 3 0 2 0 [4,9,8,2,0,1,3,7,5,6])) (DF 0) (DF 0) (DF 3) (DF 0) (SB (SW 10607 3 0 2 0 [4,9,8,2,0,1,3,7,5,6])) (DF 0) (DF 3)) (SB (SW 10854 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10900 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])))
]
private theorem sl14_ok : checkNarSlice certNarTbl 21160 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1)) (DG 4 0)) (DG 3 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21997 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DN (SW 22005 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 22001 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DN (SW 22108 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 11234 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 3 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10938 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DN (SW 10951 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0))))) (DL 0))))) (DF 4) (DF 4) (SB (SW 11192 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10936 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DN (SW 10942 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))) (SB (SW 10845 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10882 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (SB (SW 10084 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (SB (SW 11211 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 3))
]
private theorem sl15_ok : checkNarSlice certNarTbl 21161 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22026 2 3 0 1 [6,4,5,9,7,8,1,0,3,2])) (DG 3 1)) (DG 3 0)) (DG 5 0)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21999 0 2 1 3 [1,0,4,5,6,2,3,7,9,8])) (DN (SW 22005 2 0 1 3 [4,5,6,1,0,2,3,9,7,8]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 22005 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DN (SW 22114 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))))) (DL 0))) (DF 3) (DF 3) (SB (SW 10879 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10936 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DN (SW 10946 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (DG 1 0))))) (DL 0))))) (DF 1) (DF 1) (SB (SW 10900 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DL 5) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10936 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DN (SW 10946 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)))) (SB (SW 10086 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (SB (SW 11352 3 2 0 0 [3,8,9,7,6,5,4,2,1,0])) (DF 0) (DF 3)) (SB (SW 10849 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11197 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])))
]
private theorem sl16_ok : checkNarSlice certNarTbl 21162 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22471 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1))) (DG 3 1)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22008 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22034 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])))) (BS 3 (DG 4 0) (DG 6 0))) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (SB (SW 10984 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 9091 1 3 2 0 [0,4,3,8,7,9,1,6,5]))) (DF 4) (SB (SW 1256 2 0 0 0 [9,9,6,5,7,1])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 4) (DF 0) (DF 3)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22164 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) (DG 3 1))) (DG 5 0)) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22008 2 0 1 3 [4,5,6,1,0,2,3,9,7,8])) (DN (SW 22034 2 1 0 3 [5,4,6,2,3,1,0,9,8,7])))) (BS 3 (DG 3 0) (DG 6 0))) (DG 1 0))))) (DL 0))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 8459 1 3 2 0 [0,3,8,7,9,1,5,6,4]))) (DF 3) (SB (SW 1256 2 0 0 0 [9,9,6,4,7,1])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 1) (SB (SW 10897 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6))
]
private theorem sl17_ok : checkNarSlice certNarTbl 21163 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22027 3 2 0 1 [9,7,8,6,5,1,0,4,3,2])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21997 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DN (SW 22005 1 0 2 3 [2,3,4,0,1,5,6,8,7,9]))) (DG 4 0))) (DG 1 0))))) (DL 0))) (DF 4) (DF 4) (SB (SW 11191 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (DL 8) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10936 1 2 0 0 [8,4,3,2,9,6,5,7,0,1]))) (DG 1 0))))) (DL 0))))) (SB (SW 11209 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11234 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (SB (SW 10838 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10875 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (SB (SW 10090 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (SB (SW 11218 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 4))
]
private theorem sl18_ok : checkNarSlice certNarTbl 21165 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22471 0 2 1 3 [1,0,5,6,2,3,4,7,9,8])) (DG 4 1)))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22008 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DN (SW 22034 1 2 0 3 [3,2,4,5,6,0,1,8,9,7]))))) (DG 1 0))))) (DL 0))) (DF 4) (SB (SW 4542 2 0 1 0 [9,6,5,7,1,3,4])) (DF 4) (DF 4) (SB (SW 340 0 2 0 0 [7,1,9])) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 6 0)) (DG 1 0))) (BP 1 (DG 0 1) (DG 4 0)))) (DL 0)))) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10984 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DF 7) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 9090 1 3 2 0 [0,4,3,8,7,9,1,6,5]))) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4))
]
private theorem sl19_ok : checkNarSlice certNarTbl 21166 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20053 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 4) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 279 1 2 0 0 [8,4,9])) (DF 2) (DF 5) (DF 2)) (SB (SW 885 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (SB (SW 7777 0 2 3 0 [3,0,1,2,4,6,5,9,8])) (DF 0) (SB (SW 259 0 2 0 0 [3,1,4])) (DF 0) (SB (SW 918 0 3 0 0 [3,0,2,5,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 279 1 2 0 0 [0,4,1])) (DF 0) (DF 0) (DF 1))
]
private theorem sl20_ok : checkNarSlice certNarTbl 21167 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20054 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 8 1)) (DG 1 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 4) (DF 1)) (SB (SW 885 0 2 0 0 [3,0,1,4,5])) (DF 0) (DF 0) (SB (SW 7778 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0) (SB (SW 259 0 2 0 0 [3,1,4])) (DF 0) (SB (SW 918 0 2 0 0 [3,0,1,4,5]))) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 279 1 0 0 0 [8,3,7])) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 279 1 2 0 0 [0,4,1])) (DF 0) (DF 0) (DF 1))
]
private theorem sl21_ok : checkNarSlice certNarTbl 21168 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22314 0 2 3 1 [1,2,0,6,7,9,8,3,4,5]))) (DG 2 0))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21998 1 0 2 3 [3,4,5,0,1,2,6,7,8,9]))) (DG 2 0))) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 10578 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10874 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SB (SW 10593 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11233 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SB (SW 10087 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (SB (SW 341 0 3 0 0 [3,2,8])) (DF 0) (SB (SW 11227 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (SB (SW 448 0 3 0 0 [3,2,8]))) (SB (SW 10577 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11191 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])))
]
private theorem sl22_ok : checkNarSlice certNarTbl 21169 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DN (SW 22313 2 3 0 1 [6,4,5,9,7,8,1,0,3,2]))) (DG 3 0))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21999 1 3 0 2 [3,2,8,7,9,0,1,5,6,4]))) (DG 3 0))) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9981 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (SB (SW 341 0 2 0 0 [2,1,5])) (DF 0) (SB (SW 10598 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (SB (SW 448 0 2 0 0 [2,1,5]))) (SB (SW 10580 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11195 1 3 2 0 [0,2,3,8,7,9,1,5,6,4]))) (SB (SW 10579 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (SB (SW 10880 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (SB (SW 10581 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 10898 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])))
]
private theorem sl23_ok : checkNarSlice certNarTbl 21170 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22321 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))))))) (DL 0))) (SB (SW 341 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 3 0 0 [6,1,2,7,9]))) (DG 2 0))))) (DL 0)))) (DF 1) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11173 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (SB (SW 9966 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 395 2 0 0 0 [4,1,0]))) (DF 6) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 11172 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])))
]
private theorem sl24_ok : checkNarSlice certNarTbl 21171 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DN (SW 22314 3 2 0 1 [9,7,8,6,5,1,0,4,3,2]))) (DG 4 0))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22201 0 2 1 3 [1,0,5,6,2,3,4,7,9,8]))) (DG 4 0))) (DG 1 0))))) (DL 0))) (SB (SW 10593 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11233 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (SB (SW 10578 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10874 1 2 3 0 [0,2,3,4,1,5,6,8,9,7]))) (SB (SW 10577 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 11191 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (SB (SW 10087 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (SB (SW 341 2 0 0 0 [3,5,0])) (DF 0) (SB (SW 11227 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (SB (SW 448 2 0 0 0 [3,5,0])))
]
private theorem sl25_ok : checkNarSlice certNarTbl 21172 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22313 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22201 1 2 0 3 [4,3,5,6,0,1,2,8,9,7]))) (DG 2 0))) (DG 1 0))))) (DL 0))) (SB (SW 10580 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11195 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 9981 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (SB (SW 341 0 2 0 0 [3,1,5])) (DF 0) (SB (SW 10598 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (SB (SW 448 0 2 0 0 [3,1,5]))) (SB (SW 10581 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 10898 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (SB (SW 10579 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 10880 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])))
]
private theorem sl26_ok : checkNarSlice certNarTbl 21173 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20055 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22299 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 10594 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 11239 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (SB (SW 9906 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11269 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (SB (SW 9905 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11266 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (SB (SW 484 1 2 0 0 [3,4,6])) (DF 0) (SB (SW 5190 1 2 3 0 [0,3,4,5,1,6,7,2])) (DF 0) (SB (SW 10597 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (SB (SW 1074 1 3 0 0 [0,3,5,2,8])))
]
private theorem sl27_ok : checkNarSlice certNarTbl 21174 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20057 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22341 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 10625 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 883 0 3 0 0 [6,1,2,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 883 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 484 1 2 0 0 [3,4,6])) (DF 0) (DF 2) (DF 0) (SB (SW 3123 1 2 3 0 [0,3,4,5,1,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl28_ok : checkNarSlice certNarTbl 21175 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20058 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22338 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 10444 0 2 1 0 [8,2,1,0,9,7,6,3,4,5])) (DF 2) (DF 2) (DF 2)) (SB (SW 722 1 3 0 0 [6,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 3658 0 2 3 0 [3,1,4,6,7,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 227 1 3 0 0 [0,3,5])) (DF 0) (DF 2) (DF 0) (SB (SW 722 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl29_ok : checkNarSlice certNarTbl 21176 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20059 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22358 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (DG 6 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 4948 3 0 1 0 [6,9,7,8,2,1,5,3])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 6)) (SB (SW 722 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 8)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 10443 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 329 3 1 0 0 [2,8,3])) (DF 0) (DF 2) (DF 0) (SB (SW 3747 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 2))
]
private theorem sl30_ok : checkNarSlice certNarTbl 21177 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20063 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20079 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 20809 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 22389 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (SB (SW 10594 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 10625 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2)) (SB (SW 6793 0 1 3 0 [6,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 9907 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 484 1 2 0 0 [3,4,6])) (DF 0) (SB (SW 7341 1 2 3 0 [0,3,4,5,1,6,7,8,9])) (DF 0) (SB (SW 10599 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (SB (SW 1336 1 3 0 0 [0,0,3,5,2,8])))
]
private theorem sl31_ok : checkNarSlice certNarTbl 21178 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20079 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22389 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,5,4,9,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,5,4,9,7]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (SB (SW 3655 0 1 3 0 [6,0,2,3,4,5,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 9909 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 484 1 2 0 0 [3,4,6])) (DF 0) (DF 2) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl32_ok : checkNarSlice certNarTbl 21179 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20080 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22388 1 2 0 3 [4,3,5,6,7,0,1,2,9,8])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3884 0 1 2 0 [8,0,3,5,9,6,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1367 2 0 0 0 [9,9,7,8,1,2]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (SB (SW 4270 1 0 3 0 [6,4,3,5,1,2,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 954 2 3 0 0 [4,4,6,7,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (DF 8) (DF 0) (DF 2) (DF 0) (SB (SW 3126 1 2 3 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 2))
]
private theorem sl33_ok : checkNarSlice certNarTbl 21180 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20081 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22393 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5523 2 1 0 0 [9,6,5,8,3,7,1,2]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1367 2 0 0 0 [9,9,6,7,1,2]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (SB (SW 5616 1 0 3 0 [5,4,3,1,2,6,8,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 6)) (SB (SW 954 2 3 0 0 [4,4,5,6,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 8)) (DF 7) (DF 0) (DF 2) (DF 0) (SB (SW 4277 1 2 3 0 [0,3,4,1,6,2,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl34_ok : checkNarSlice certNarTbl 21181 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20070 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22379 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 484 1 2 0 0 [3,4,6])) (DF 0) (SB (SW 5192 1 2 3 0 [0,3,4,5,1,6,8,9])) (DF 0) (SB (SW 10600 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (SB (SW 1337 1 3 0 0 [0,0,3,5,2,8]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20071 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22378 1 2 0 3 [4,3,5,6,7,0,1,2,9,8]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 9910 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (DF 8) (DF 0) (SB (SW 7343 1 2 3 0 [0,3,4,5,1,6,2,9,8])) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 1074 1 2 0 0 [0,3,4,1,6])))
]
private theorem sl35_ok : checkNarSlice certNarTbl 21182 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20072 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22392 1 2 0 3 [4,3,5,6,0,1,2,8,9,7]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 6)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 8)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 7) (DF 0) (SB (SW 10200 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1074 1 2 0 0 [0,3,4,1,5]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20076 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22384 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10625 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 484 1 2 0 0 [3,4,6])) (DF 0) (DF 2) (DF 0) (SB (SW 5620 1 2 3 0 [0,3,4,5,1,6,7,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl36_ok : checkNarSlice certNarTbl 21184 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20077 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22383 1 2 0 3 [4,3,5,6,7,0,1,2,9,8])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10444 0 2 1 0 [8,2,1,0,9,7,6,3,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 4821 0 2 3 0 [3,0,1,2,4,6,7,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 229 1 3 0 0 [0,3,5])) (DF 0) (DF 2) (DF 0) (DF 8) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20078 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15921 1 2 0 3 [4,3,6,0,1,2,8,9,7])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 6)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 8)) (DF 2) (SB (SW 10443 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 525 1 3 0 0 [0,3,2,8])) (DF 0) (DF 2) (DF 0) (DF 7) (DF 0) (DF 0) (DF 2))
]
private theorem sl37_ok : checkNarSlice certNarTbl 21186 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20082 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20091 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 7996 2 0 1 0 [9,7,6,2,0,8,4,3,5])) (DF 2) (DF 2) (SB (SW 405 1 2 0 0 [8,4,9])) (SB (SW 11239 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 9917 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11312 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SB (SW 9914 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11291 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10184 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DF 0) (DF 0) (DF 2))
]
private theorem sl38_ok : checkNarSlice certNarTbl 21188 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20083 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20092 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 6386 0 2 1 0 [8,2,1,0,9,7,6,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (SB (SW 11269 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 10154 3 0 1 0 [7,9,8,2,1,0,6,5,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11243 1 0 3 0 [6,4,3,5,0,1,2,7,8,9]))) (SB (SW 9915 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11278 2 3 0 0 [4,6,7,5,9,8,3,1,2,0]))) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10148 3 2 1 0 [2,8,9,1,7,6,0,5,4,3])) (DF 0) (DF 0) (DF 2))
]
private theorem sl39_ok : checkNarSlice certNarTbl 21189 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20084 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20093 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 10137 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11251 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 9916 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11281 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (SB (SW 1074 2 1 0 0 [9,6,5,8,4])) (DF 2) (DF 2) (SB (SW 405 1 2 0 0 [8,4,9])) (SB (SW 11266 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10135 3 2 1 0 [2,7,9,8,1,6,5,0,4,3])) (DF 0) (DF 0) (DF 2))
]
private theorem sl40_ok : checkNarSlice certNarTbl 21190 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20091 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 405 1 2 0 0 [8,4,9])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 3617 0 1 3 0 [6,1,0,2,4,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 2679 0 2 3 0 [3,0,1,2,4,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 7971 3 1 2 0 [2,8,0,5,3,4,1,7,6])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20092 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1071 3 1 0 0 [7,9,6,5,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 888 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 1071 3 1 0 0 [2,8,0,5,3])) (DF 0) (DF 0) (DF 2))
]
private theorem sl41_ok : checkNarSlice certNarTbl 21191 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20093 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 3104 3 1 0 0 [6,9,5,3,2,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 6)) (SB (SW 2679 0 2 3 0 [3,0,1,2,4,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 8)) (SB (SW 405 1 2 0 0 [8,4,9])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 4173 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 2))
]
private theorem sl42_ok : checkNarSlice certNarTbl 21193 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20085 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11239 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11061 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 9921 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11314 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SB (SW 9918 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11313 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10603 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 2))
]
private theorem sl43_ok : checkNarSlice certNarTbl 21194 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20086 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11269 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11091 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10595 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11245 1 0 3 0 [6,4,3,5,0,1,2,7,8,9]))) (SB (SW 9919 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11284 2 3 0 0 [4,6,7,5,9,8,3,1,2,0]))) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10602 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl44_ok : checkNarSlice certNarTbl 21195 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20087 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11266 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10947 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10596 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11252 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 9920 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11287 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10606 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 2))
]
private theorem sl45_ok : checkNarSlice certNarTbl 21196 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20088 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 614 1 2 0 0 [8,8,4,9]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 574 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 574 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 723 1 3 0 0 [0,3,5,2])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20089 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 2174 0 2 1 0 [8,9,6,5]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (SB (SW 724 1 3 0 0 [6,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 2689 0 3 2 0 [3,0,2,8,9,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl46_ok : checkNarSlice certNarTbl 21197 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20090 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 2174 0 1 2 0 [7,8,4,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (SB (SW 2566 0 1 3 0 [1,0,2,4,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 6)) (SB (SW 574 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 8)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 3933 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 2))
]
private theorem sl47_ok : checkNarSlice certNarTbl 21199 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20099 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22375 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 3027 3 0 1 0 [6,7,8,1,0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (SB (SW 484 1 2 0 0 [2,3,5])) (DF 0) (DF 7) (DF 0) (SB (SW 4271 1 3 2 0 [0,2,4,3,8,7,1])) (DF 0) (DF 0) (DF 7)) (DF 4) (DF 4) (SB (SW 5451 0 2 1 0 [7,1,0,9,6,8,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 405 1 2 0 0 [8,3,9]))) (SB (SW 9923 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl48_ok : checkNarSlice certNarTbl 21200 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20097 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22298 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9929 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 11315 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (SB (SW 484 1 2 0 0 [2,3,5])) (DF 0) (SB (SW 7334 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (SB (SW 10598 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (SB (SW 7997 1 2 3 0 [0,2,3,4,1,5,6,8,7]))) (SB (SW 10022 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11247 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))) (SB (SW 9924 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11238 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])))
]
private theorem sl49_ok : checkNarSlice certNarTbl 21201 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20098 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22340 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 4950 3 0 1 0 [6,9,7,8,1,4,2,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (SB (SW 484 1 2 0 0 [2,3,5])) (DF 0) (DF 7) (DF 0) (SB (SW 722 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10545 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 4823 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl50_ok : checkNarSlice certNarTbl 21202 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20103 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22390 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])) (DG 4 1)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,4,3,9,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,4,3,9,6]))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 4)) (SB (SW 3659 0 1 3 0 [5,0,2,3,4,7,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,4,8])) (DF 0) (DF 0) (DF 7)) (SB (SW 6711 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl51_ok : checkNarSlice certNarTbl 21203 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20101 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22380 1 2 0 3 [3,2,4,5,6,0,1,8,9,7]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (DF 7) (DF 0) (SB (SW 4631 1 2 3 0 [2,3,4,5,8,9,7])) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 4251 1 2 3 0 [0,2,3,4,1,8,9]))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20102 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22385 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])) (DG 4 1)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (SB (SW 484 1 2 0 0 [2,3,5])) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7)) (DF 4) (SB (SW 10545 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl52_ok : checkNarSlice certNarTbl 21204 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20104 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20107 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9930 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 11316 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 10601 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 7)) (SB (SW 5451 0 2 1 0 [7,1,0,9,6,8,3,4])) (DF 4) (DF 4) (SB (SW 405 1 2 0 0 [8,3,9])) (SB (SW 11247 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4)) (SB (SW 9926 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11292 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])))
]
private theorem sl53_ok : checkNarSlice certNarTbl 21206 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20107 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 3660 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 4602 3 2 1 0 [7,9,8,6,5,3,2])) (DF 0) (DF 0) (DF 7)) (SB (SW 405 1 2 0 0 [8,3,9])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 4824 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20105 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11247 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10891 0 2 1 0 [7,1,0,9,5,6,8,2,3,4]))) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 9931 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 11317 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 10604 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 7)) (SB (SW 9927 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11293 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])))
]
private theorem sl54_ok : checkNarSlice certNarTbl 21207 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20106 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 2174 0 1 2 0 [7,8,3,6]))) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4)) (SB (SW 2703 0 1 3 0 [5,0,3,4,7,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 724 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 7)) (SB (SW 4825 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl55_ok : checkNarSlice certNarTbl 21209 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20191 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22949 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 883 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 3 2 0 0 [5,8,9,4,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10446 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 21210 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20192 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22982 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1)) (DG 6 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 688 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6386 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 8079 1 0 3 0 [5,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 2776 3 2 1 0 [2,7,9,1,6,0])) (DF 0) (DF 0) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 21211 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20193 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22958 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1)) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 688 2 3 0 0 [3,6,7,9])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7996 3 0 2 0 [4,9,8,0,1,3,7,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 7922 0 1 2 0 [8,2,0,1,9,3,5,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10445 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 9655 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 1) (DF 0) (SB (SW 688 2 3 0 0 [1,5,7,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl58_ok : checkNarSlice certNarTbl 21212 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20200 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20215 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 20853 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 22976 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9932 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 833 0 2 0 0 [3,0,1,4,6])) (DR 5))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 5) (SB (SW 722 1 2 0 0 [8,5,4,7])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10450 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 21213 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20202 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20218 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 20859 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DN (SW 23454 1 0 3 2 [3,4,0,2,1,8,9,6,5,7])))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 4826 0 2 3 0 [3,0,1,6,7,4,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 9667 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DR 4))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 4) (SB (SW 4948 2 0 1 0 [9,7,5,6,1,2,8,3])) (DF 2) (DF 2) (DF 4) (DF 4) (SB (SW 8079 1 0 2 0 [8,3,0,2,1,9,6,5,7])) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 10447 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 329 2 1 0 0 [1,6,3])) (DF 0) (DF 1) (DF 0) (SB (SW 4959 2 1 3 0 [1,5,6,0,3,4,2,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl60_ok : checkNarSlice certNarTbl 21214 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20215 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22976 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 5521 1 0 2 0 [8,5,3,4,2,1,9,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4169 1 2 0 0 [8,5,4,3,9,6,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 786 3 1 0 0 [9,8,5,4])) (DF 1) (DF 1) (DF 1)) (SB (SW 9933 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl61_ok : checkNarSlice certNarTbl 21215 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20216 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22975 1 2 0 3 [4,3,5,6,7,0,1,2,9,8])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7919 0 1 2 0 [8,2,0,1,3,5,4,9,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4299 2 1 0 0 [9,6,5,3,8,0,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [6,5,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 883 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 8) (DF 0) (DF 1) (DF 0) (SB (SW 4279 1 2 3 0 [0,3,4,5,6,2,9])) (DF 0) (DF 0) (DF 1))
]
private theorem sl62_ok : checkNarSlice certNarTbl 21216 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20217 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22985 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10397 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7907 1 2 0 0 [8,4,3,9,6,7,0,1,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 718 3 1 0 0 [6,9,8,5])) (DF 1) (DF 1) (DF 1)) (SB (SW 883 0 2 0 0 [3,0,1,4,5])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 7) (DF 0) (DF 1) (DF 0) (SB (SW 4281 1 2 3 0 [0,3,4,5,2,8,9])) (DF 0) (DF 0) (DF 1))
]
private theorem sl63_ok : checkNarSlice certNarTbl 21217 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20218 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23454 1 0 3 2 [3,4,0,2,1,8,9,6,5,7])) (DG 2 1))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,4,9,9,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,4,9,9,6])) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (SB (SW 3620 0 2 3 0 [3,0,1,6,7,4,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [6,4,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 329 2 1 0 0 [1,6,3])) (DF 0) (DF 1) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,4,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl64_ok : checkNarSlice certNarTbl 21218 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20219 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23008 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10385 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1367 1 0 0 0 [9,9,4,8,0,2])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (SB (SW 6900 2 0 3 0 [3,6,5,7,1,0,2,4,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10451 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 1) (DF 0) (SB (SW 2779 2 3 1 0 [1,5,7,0,3,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl65_ok : checkNarSlice certNarTbl 21219 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20220 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23011 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,4,9,9,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,4,9,9,6])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [6,4,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 6901 2 0 3 0 [3,6,5,1,0,2,4,9,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 0) (SB (SW 3139 1 2 3 0 [0,3,4,5,8,9])) (DF 0) (DF 0) (DF 1))
]
private theorem sl66_ok : checkNarSlice certNarTbl 21220 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20203 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22637 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10455 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20204 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22965 1 2 0 3 [4,3,5,6,7,0,1,2,9,8])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10627 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 883 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 8) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1))
]
private theorem sl67_ok : checkNarSlice certNarTbl 21221 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 20205 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22616 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10629 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 8) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20206 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22649 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 10452 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 228 1 3 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 2775 2 1 3 0 [1,5,6,0,3,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl68_ok : checkNarSlice certNarTbl 21223 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20207 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22693 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10453 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20208 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22609 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10454 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 21225 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20209 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22970 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 833 0 2 0 0 [3,0,1,4,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl70_ok : checkNarSlice certNarTbl 21227 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20210 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22969 1 2 0 3 [4,3,5,6,7,0,1,2,9,8])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 883 0 2 0 0 [3,0,1,4,6])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 1168 0 3 0 0 [3,0,2,5,5,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (SB (SW 10446 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [6,5,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 21228 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20211 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22984 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 6388 0 2 3 0 [3,0,1,2,4,6,7,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 5641 1 0 3 0 [5,3,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (SB (SW 227 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl72_ok : checkNarSlice certNarTbl 21229 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20212 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23443 1 0 3 2 [3,4,0,2,1,8,9,6,5,7])) (DG 2 1))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 9668 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (SB (SW 8079 1 0 2 0 [8,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [6,4,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 229 1 3 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (SB (SW 3748 2 1 3 0 [1,5,6,0,3,4,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl73_ok : checkNarSlice certNarTbl 21230 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20213 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22998 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 9) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 4522 3 0 2 0 [4,9,8,0,3,7,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (SB (SW 7922 0 1 2 0 [8,2,0,1,9,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10456 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 6351 1 2 3 0 [0,3,4,1,5,7,2,9,8])) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1))
]
private theorem sl74_ok : checkNarSlice certNarTbl 21231 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20214 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23002 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 10881 2 0 3 0 [3,6,5,1,0,2,4,9,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 10445 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 9658 1 2 3 0 [0,3,4,1,6,5,2,8,9,7])) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20223 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22963 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10372 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 461 3 1 0 0 [7,8,2])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 9934 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl75_ok : checkNarSlice certNarTbl 21232 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20221 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22337 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 7923 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 484 1 3 0 0 [2,4,7])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1)) (SB (SW 722 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 4268 3 0 2 0 [4,8,7,9,0,1,6])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl76_ok : checkNarSlice certNarTbl 21234 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20222 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22948 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 6715 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 3 2 0 0 [4,8,9,3,6])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10460 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 2 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4))
]
private theorem sl77_ok : checkNarSlice certNarTbl 21235 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20226 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22977 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])) (DG 4 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3886 0 2 1 0 [7,1,9,8,2,3,4])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4168 1 2 0 0 [8,4,3,2,9,5,7])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 786 3 1 0 0 [9,8,4,3])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1)) (SB (SW 9936 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20224 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22607 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10462 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl78_ok : checkNarSlice certNarTbl 21236 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20225 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22971 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])) (DG 4 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 833 0 2 0 0 [2,0,1,3,5])) (DR 4))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 2 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20229 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23427 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 3029 3 0 2 0 [3,7,9,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 5) (DF 0) (DF 3)) (SB (SW 461 3 1 0 0 [7,8,2])) (DF 0) (DF 1) (DF 0) (SB (SW 2309 2 3 1 0 [1,4,6,7,0])) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 992 3 1 0 0 [6,9,5,5,3])) (DF 1) (DF 1) (DF 1))
]
private theorem sl79_ok : checkNarSlice certNarTbl 21238 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20227 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22339 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 3 0)) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 722 3 2 0 0 [3,8,9,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (SB (SW 484 1 3 0 0 [2,3,7])) (DF 0) (DF 1) (DF 0) (SB (SW 4957 2 3 1 0 [1,4,6,5,9,7,8,2])) (DF 0) (DF 0) (DF 1)) (SB (SW 3703 0 2 1 0 [7,9,4,6,5,8,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 10457 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl80_ok : checkNarSlice certNarTbl 21240 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20228 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22978 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 688 3 2 0 0 [3,8,9,5])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9669 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 227 1 3 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 10546 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 21241 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20232 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23458 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,3,9,9,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,3,9,9,5])) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 3)) (SB (SW 3620 0 2 3 0 [2,0,1,5,6,3,9])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,3,8])) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [5,3,9])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20230 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22613 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 10459 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl82_ok : checkNarSlice certNarTbl 21242 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20231 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23447 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DL 3) (BP 3 (DN (SW 9671 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DR 3))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 229 1 3 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (SB (SW 10546 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [5,3,6,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl83_ok : checkNarSlice certNarTbl 21244 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20371 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 20653 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21025 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23451 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16168 1 0 3 2 [3,5,4,0,2,8,9,6,7])) (DG 2 1)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 7921 0 1 2 0 [8,2,0,3,5,4,9,6,7])) (DN (SW 472 1 2 0 0 [5,4,7]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 4342 0 1 2 0 [8,2,0,5,4,9,7])) (DN (SW 472 1 2 0 0 [5,4,7]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 774 2 1 0 0 [9,7,6,4]))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 4) (SB (SW 4270 1 0 3 0 [6,4,3,5,1,2,8])) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 373 1 3 0 0 [6,5,9])) (DF 1)) (SB (SW 6726 0 3 2 0 [3,0,2,5,8,9,4,7,6])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 8) (DF 0) (DF 2) (DF 0) (SB (SW 8019 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0) (DF 0) (DF 2))
]
private theorem sl84_ok : checkNarSlice certNarTbl 21245 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20372 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 20654 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21031 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23457 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22431 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 10400 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DN (SW 712 1 2 0 0 [8,9,5,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 5542 1 0 2 0 [8,3,4,7,0,2,9,6])) (DN (SW 712 1 2 0 0 [8,9,5,6]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 774 2 1 0 0 [9,6,5,4]))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 4) (SB (SW 5616 1 0 3 0 [5,4,3,1,2,6,8,7])) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 718 3 1 0 0 [6,9,8,5])) (DF 1)) (SB (SW 9940 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 7) (DF 0) (DF 2) (DF 0) (SB (SW 8021 1 2 3 0 [0,3,4,1,5,6,2,8,9])) (DF 0) (DF 0) (DF 2))
]
private theorem sl85_ok : checkNarSlice certNarTbl 21246 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20365 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20476 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 20982 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23434 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 9) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 10627 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1)) (SB (SW 9942 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 8) (DF 0) (SB (SW 7354 1 2 3 0 [0,3,4,5,6,7,2,9,8])) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 740 2 3 0 0 [1,2,9,8])))
]
private theorem sl86_ok : checkNarSlice certNarTbl 21247 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 20366 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20479 0 1 3 2 [0,2,1,3,4,7,8,9,5,6]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 20991 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22678 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 9) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 10629 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 8) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 7) (DF 0) (SB (SW 10203 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 740 2 3 0 0 [1,2,9,7])))
]
private theorem sl87_ok : checkNarSlice certNarTbl 21248 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20368 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 20584 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21010 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23438 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9943 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 1168 0 3 0 0 [3,0,2,5,5,8])) (DG 2 1))) (DR 4))) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (SB (SW 10450 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 9) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 730 1 3 0 0 [6,5,7,9])) (DF 1)) (SB (SW 229 1 3 0 0 [0,3,5])) (DF 0) (DF 2) (DF 0) (DF 8) (DF 0) (DF 0) (DF 2))
]
private theorem sl88_ok : checkNarSlice certNarTbl 21249 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20369 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 20587 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21016 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23456 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 4638 3 0 2 0 [8,7,9,2,0,1,5])) (DG 2 1))) (DR 4))) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 4) (DF 9) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 5641 1 0 3 0 [5,3,1,2,6,8,7,9])) (DF 1)) (DF 2) (SB (SW 10447 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (SB (SW 525 1 3 0 0 [0,3,2,8])) (DF 0) (DF 2) (DF 0) (DF 7) (DF 0) (DF 0) (DF 2))
]
private theorem sl89_ok : checkNarSlice certNarTbl 21250 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20374 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20383 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9667 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 10154 3 0 1 0 [7,9,8,2,1,0,6,5,3,4])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 7) (DF 1)) (SB (SW 3622 0 2 3 0 [3,0,1,2,4,6,7])) (DF 0) (DF 0) (SB (SW 721 3 2 0 0 [5,4,4,7])) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10161 3 2 1 0 [2,8,9,1,7,6,0,5,4,3])) (DF 0) (DF 0) (DF 2))
]
private theorem sl90_ok : checkNarSlice certNarTbl 21251 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20375 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20384 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 3697 0 3 2 0 [3,2,8,9,4,6,5])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 506 2 3 0 0 [5,6,8])) (DG 8 0)) (DG 2 0)) (DR 4))) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 4) (SB (SW 10137 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 6) (DF 1)) (SB (SW 833 0 1 0 0 [7,2,0,8,3])) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10139 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20383 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 1071 3 1 0 0 [7,9,6,5,4])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 7) (DF 1)) (SB (SW 888 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 1071 3 1 0 0 [2,8,0,5,3])) (DF 0) (DF 0) (DF 2))
]
private theorem sl91_ok : checkNarSlice certNarTbl 21252 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20384 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (SB (SW 3104 3 1 0 0 [6,9,5,3,2,1])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 6) (DF 1)) (SB (SW 744 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 5527 3 1 2 0 [2,7,8,0,3,4,1,6])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20377 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 11162 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DG 7 0)))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 10595 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 7) (DF 1)) (SB (SW 745 2 3 0 0 [4,6,7,9])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10609 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl92_ok : checkNarSlice certNarTbl 21254 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20378 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 11126 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 6 0)))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 10596 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 6) (DF 1)) (SB (SW 745 2 3 0 0 [4,5,6,9])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10610 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 2))
]
private theorem sl93_ok : checkNarSlice certNarTbl 21256 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20380 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (DL 9))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (SB (SW 2707 0 2 3 0 [3,1,2,4,6,7])) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 214 2 3 0 0 [4,7])) (DG 2 1)) (DG 2 0)) (DR 4))) (DG 0 0)) (DL 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 4) (SB (SW 724 1 3 0 0 [6,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 7) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl94_ok : checkNarSlice certNarTbl 21257 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20381 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 574 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 214 2 3 0 0 [4,6])) (DG 2 1)) (DG 2 0)) (DR 4))) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (DL 9))) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 8) (DF 0) (DF 0) (DF 8) (DF 0) (DF 4) (DF 0) (DF 4))) (DF 2) (DF 2) (DF 2)) (DF 4) (SB (SW 2566 0 1 3 0 [1,0,2,4,9])) (DF 1) (DF 1) (DF 4) (DF 4) (DF 6) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 5222 3 1 2 0 [2,7,8,0,3,4,1,6])) (DF 0) (DF 0) (DF 2))
]
private theorem sl95_ok : checkNarSlice certNarTbl 21258 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20653 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23451 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16168 1 0 2 3 [3,4,5,0,1,6,7,8,9])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 472 1 2 0 0 [5,4,7])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 2 0 0 [5,4,7])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 770 1 2 0 0 [8,4,9,7])) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 472 1 3 0 0 [4,5,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 3 0 0 [4,5,9])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 774 3 1 0 0 [7,9,8,5])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 7) (DF 2))) (DF 1)) (SB (SW 6727 0 2 3 0 [3,0,1,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 1) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl96_ok : checkNarSlice certNarTbl 21259 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 20654 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23457 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22431 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DL 6) (BP 3 (DN (SW 712 1 3 0 0 [5,6,8,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 712 1 3 0 0 [5,6,8,9])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 5955 1 0 3 0 [5,3,0,1,2,6,8,9])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 712 1 2 0 0 [8,9,5,6])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 712 1 2 0 0 [8,9,5,6])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 774 2 1 0 0 [9,6,5,4])) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1))) (DF 2)) (SB (SW 6232 3 0 2 0 [8,7,9,2,0,1,6,5])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 7) (DF 0) (DF 1) (DF 0) (SB (SW 954 1 2 0 0 [0,0,3,4,5])) (DF 0) (DF 0) (DF 1))
]
private theorem sl97_ok : checkNarSlice certNarTbl 21260 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20655 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23635 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22564 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,7])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,7])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 2494 0 1 2 0 [8,9,3,5,7])) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 7904 1 3 0 0 [6,3,4,7,8,5,0,2,1])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 1367 1 0 0 0 [6,6,3,5,0,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 5691 0 1 3 0 [5,1,0,2,6,4,7,9])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2))) (DF 1)) (SB (SW 1120 2 3 0 0 [3,6,7,4,9])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 5) (DF 0) (DF 1) (DF 0) (SB (SW 1120 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl98_ok : checkNarSlice certNarTbl 21261 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20477 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22760 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 1) (DF 0) (SB (SW 3131 1 2 3 0 [0,3,4,5,2,9])) (DF 0) (DF 0) (DF 1))
]
private theorem sl99_ok : checkNarSlice certNarTbl 21262 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20476 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23434 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 9957 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 8) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1))
]
private theorem sl100_ok : checkNarSlice certNarTbl 21263 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20479 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22678 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DL 6) (BP 3 (DG 2 1) (DN (SW 711 1 3 0 0 [5,6,8,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 711 1 3 0 0 [5,6,8,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl101_ok : checkNarSlice certNarTbl 21264 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20478 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22763 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 711 1 3 0 0 [6,7,8,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 711 1 3 0 0 [6,7,8,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 5) (DF 0) (DF 1) (DF 0) (SB (SW 2458 1 2 3 0 [0,3,1,6,7])) (DF 0) (DF 0) (DF 1))
]
private theorem sl102_ok : checkNarSlice certNarTbl 21265 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20481 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22699 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 7902 1 3 0 0 [6,3,4,7,9,8,5,0,1]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 1367 1 0 0 0 [6,6,3,5,0,1]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 5) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1))
]
private theorem sl103_ok : checkNarSlice certNarTbl 21266 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20480 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22677 3 1 0 2 [8,7,9,4,3,2,0,1,6,5])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl104_ok : checkNarSlice certNarTbl 21267 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20585 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23437 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 7920 0 1 3 0 [6,1,0,2,3,4,5,7,8])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 3163 3 0 1 0 [7,6,1,0,5,4])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 373 1 2 0 0 [8,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 1) (DF 0) (SB (SW 4282 1 2 3 0 [0,3,4,5,1,7,9])) (DF 0) (DF 0) (DF 1))
]
private theorem sl105_ok : checkNarSlice certNarTbl 21268 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20584 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23438 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 7878 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 5531 1 0 3 0 [6,4,3,5,0,1,2,8])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 786 2 1 0 0 [7,6,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 9958 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 229 1 3 0 0 [0,3,5])) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1))
]
private theorem sl106_ok : checkNarSlice certNarTbl 21269 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 20587 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23456 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DL 6) (BP 3 (DN (SW 7882 1 0 3 0 [5,4,3,0,1,2,6,8,7])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 7893 1 0 3 0 [5,4,3,0,1,2,8,7,9])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (SB (SW 373 1 2 0 0 [8,4,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 525 1 3 0 0 [0,3,2,8])) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl107_ok : checkNarSlice certNarTbl 21270 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20586 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23446 1 0 3 2 [3,4,0,2,1,8,9,6,5,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 10402 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 7909 1 0 3 0 [6,3,4,5,0,1,2,7,8])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 718 2 1 0 0 [9,7,6,8])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 6) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 5) (DF 0) (DF 1) (DF 0) (SB (SW 4284 1 3 2 0 [0,3,4,9,1,6,7])) (DF 0) (DF 0) (DF 1))
]
private theorem sl108_ok : checkNarSlice certNarTbl 21271 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20589 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23621 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 1375 1 3 0 0 [6,6,3,4,7,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 1367 1 0 0 0 [6,6,3,5,0,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 373 1 2 0 0 [9,3,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 5) (DF 0) (DF 1) (DF 0) (DF 8) (DF 0) (DF 0) (DF 1))
]
private theorem sl109_ok : checkNarSlice certNarTbl 21272 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20588 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23619 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 5538 1 3 0 0 [6,3,4,9,7,5,0,1])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 1367 1 0 0 0 [6,6,3,5,0,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (SB (SW 10451 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl110_ok : checkNarSlice certNarTbl 21273 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20658 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23421 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22493 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 5146 0 1 3 0 [5,0,2,3,4,6,8,9])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3172 3 1 0 0 [6,9,8,7,3,5])) (DG 4 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 4336 3 1 0 0 [6,9,8,7,4,3,5])) (DR 6)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 1) (DF 0) (SB (SW 3121 1 3 2 0 [0,2,4,3,7,9])) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 9959 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl111_ok : checkNarSlice certNarTbl 21274 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20656 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22386 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 3884 0 1 3 0 [5,0,2,3,6,8,9]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 3065 3 1 0 0 [6,9,8,7,3,5]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 1) (DF 0) (SB (SW 3137 1 3 2 0 [0,4,3,7,9,6])) (DF 0) (DF 0) (DF 1)) (SB (SW 4876 0 1 2 0 [7,0,1,8,2,4,3,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 954 3 2 0 0 [4,4,8,9,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl112_ok : checkNarSlice certNarTbl 21275 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20657 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22972 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 5118 0 1 3 0 [5,1,0,3,4,6,7,8])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1002 3 0 0 0 [6,6,7,5,1])) (DG 4 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 373 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 924 3 2 0 0 [4,8,9,3,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl113_ok : checkNarSlice certNarTbl 21276 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23452 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 16168 1 0 2 3 [2,3,4,0,1,5,6,8,9])) (DG 6 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 472 1 3 0 0 [3,4,9])) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 472 1 3 0 0 [3,4,9])) (DG 4 1)))) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 774 3 1 0 0 [6,9,8,4])) (DR 6)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,6])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,6])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 770 1 2 0 0 [8,3,9,6])) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1))) (DF 4)) (DF 5) (DF 0) (DF 1) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,4,8])) (DF 0) (DF 0) (DF 1)) (SB (SW 6727 0 2 3 0 [2,0,1,3,5,6,4,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl114_ok : checkNarSlice certNarTbl 21277 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20659 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22675 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl115_ok : checkNarSlice certNarTbl 21278 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23440 1 0 3 2 [2,4,3,0,1,8,7,9,5,6])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 5545 0 1 3 0 [5,1,0,3,4,6,7,8])) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 3163 3 0 1 0 [6,5,1,0,4,3])) (DG 4 1)))) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (SB (SW 373 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl116_ok : checkNarSlice certNarTbl 21279 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 20664 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23430 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22331 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 6 1)) (DG 3 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 437 1 3 0 0 [5,3,9])) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10134 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 4183 1 3 0 0 [5,3,6,8,9,7,4])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 845 1 0 0 0 [5,5,2,4,1])) (DR 6)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (SB (SW 9960 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 5) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 1) (DF 0) (SB (SW 3107 2 1 3 0 [1,5,0,2,3,9])) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl117_ok : checkNarSlice certNarTbl 21280 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20662 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22387 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 10371 3 0 1 0 [6,9,7,8,4,1,0,5,3,2]))) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 4164 3 1 0 0 [6,9,8,7,5,3,4]))) (DG 3 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (SB (SW 954 3 2 0 0 [3,3,8,9,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (DF 4) (DF 0) (DF 1) (DF 0) (SB (SW 3145 1 2 3 0 [0,1,6,8,9,7])) (DF 0) (DF 0) (DF 1)) (SB (SW 4877 0 1 2 0 [7,0,1,8,2,3,9,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl118_ok : checkNarSlice certNarTbl 21281 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 20663 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22981 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10398 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1002 3 0 0 0 [6,6,7,4,1])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (SB (SW 4842 0 2 3 0 [2,0,1,5,6,3,7,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 1) (DF 0) (SB (SW 722 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 718 2 1 0 0 [9,6,5,8])) (DF 3) (DF 3) (DF 3))
]
private theorem sl119_ok : checkNarSlice certNarTbl 21282 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20667 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23461 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 22556 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 6 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DN (SW 712 1 2 0 0 [8,9,5,6])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 712 1 2 0 0 [8,9,5,6])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 3180 0 2 1 0 [7,1,9,6,5,8])) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 5) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 712 1 3 0 0 [5,6,8,9])) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 712 1 3 0 0 [5,6,8,9])) (DG 3 1)))) (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 774 3 1 0 0 [6,9,8,3])) (DR 6)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3))) (DF 1)) (SB (SW 9962 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 1) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,3,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl120_ok : checkNarSlice certNarTbl 21283 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20665 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22676 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 711 1 3 0 0 [5,6,8,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 711 1 3 0 0 [5,6,8,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl121_ok : checkNarSlice certNarTbl 21284 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20666 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23450 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 10403 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 7910 1 0 3 0 [5,2,3,4,0,1,6,8,7])) (DG 3 1)))) (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 5) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (SB (SW 718 2 1 0 0 [9,6,5,8])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl122_ok : checkNarSlice certNarTbl 21285 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22479 0 3 1 2 [2,0,1,8,9,3,5,4,6,7]))) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22321 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 341 0 3 0 0 [6,2,9])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 4 0)) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1091 0 3 0 0 [6,1,2,7,9]))) (DG 2 0))))) (DL 6)))) (DF 1) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11173 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))) (SB (SW 9966 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 395 2 0 0 0 [4,1,0]))) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 11172 2 3 1 0 [1,6,7,2,9,8,0,4,5,3]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20467 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22735 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 0) (SB (SW 3920 1 2 3 0 [0,3,4,5,1,6,8])) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 773 2 3 0 0 [1,6,7,2])))
]
private theorem sl123_ok : checkNarSlice certNarTbl 21286 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20468 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22668 3 1 0 2 [8,7,9,3,4,2,0,1,6,5]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 7) (DF 0) (SB (SW 5202 1 2 3 0 [0,3,4,1,5,6,2,7])) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 773 3 2 0 0 [2,7,9,1]))),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20469 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16350 2 1 0 3 [6,5,7,3,4,1,0,2,8]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (SB (SW 1112 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 773 2 3 0 0 [1,5,7,2])))
]
private theorem sl124_ok : checkNarSlice certNarTbl 21288 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20470 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 18003 1 0 2 3 [3,4,5,0,1,2,6,8,9])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10627 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20471 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22750 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10455 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 228 1 2 0 0 [0,3,4])) (DF 0) (DF 2) (DF 0) (DF 8) (DF 0) (DF 0) (DF 2))
]
private theorem sl125_ok : checkNarSlice certNarTbl 21290 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20472 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22754 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (SB (SW 10452 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 228 1 2 0 0 [0,3,4])) (DF 0) (DF 2) (DF 0) (DF 7) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20473 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22672 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10629 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl126_ok : checkNarSlice certNarTbl 21292 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20474 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22671 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10454 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20475 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22697 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (SB (SW 10453 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl127_ok : checkNarSlice certNarTbl 21294 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20482 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20500 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 4522 2 0 1 0 [9,7,6,2,8,4,5])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 9964 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20483 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20501 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9668 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10158 3 2 1 0 [2,8,9,1,7,6,0,5,4,3])) (DF 0) (DF 0) (DF 2))
]
private theorem sl128_ok : checkNarSlice certNarTbl 21296 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20484 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20502 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 833 0 1 0 0 [7,2,0,8,3])) (DF 2) (DF 2) (DF 6) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10138 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20485 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20503 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 10881 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 6) (DF 0) (DF 6)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl129_ok : checkNarSlice certNarTbl 21298 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20487 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20504 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 6388 0 1 2 0 [8,2,0,1,9,3,5,6,7])) (DF 2) (DF 2) (DF 7) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20486 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20505 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 1168 0 2 0 0 [7,2,1,9,9,5])) (DF 2) (DF 2) (DF 9) (DF 9) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl130_ok : checkNarSlice certNarTbl 21300 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20500 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 3626 0 2 3 0 [3,0,1,2,4,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20501 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 1071 3 1 0 0 [2,8,0,5,3])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20502 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 3070 3 1 2 0 [2,7,8,0,3,4])) (DF 0) (DF 0) (DF 2))
]
private theorem sl131_ok : checkNarSlice certNarTbl 21302 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20503 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 6) (DF 0) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20504 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20505 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl132_ok : checkNarSlice certNarTbl 21305 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20488 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 10990 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 9965 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 11010 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10611 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl133_ok : checkNarSlice certNarTbl 21308 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20490 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 11007 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 10612 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (DN (SW 10978 2 0 1 0 [9,7,5,6,1,2,0,8,3,4]))))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 6)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl134_ok : checkNarSlice certNarTbl 21310 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20493 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 11108 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20492 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 9) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 11052 2 0 1 0 [9,5,6,7,1,2,0,8,3,4]))))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl135_ok : checkNarSlice certNarTbl 21312 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20494 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (DL 9))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 574 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20495 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (DL 9))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 2))
]
private theorem sl136_ok : checkNarSlice certNarTbl 21314 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20496 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (DL 9))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (SB (SW 3132 1 2 3 0 [0,3,4,6,2,8])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20497 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (DL 9))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20498 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 7 0)))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2))
]
private theorem sl137_ok : checkNarSlice certNarTbl 21316 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20499 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DL 9))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20508 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23417 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (DF 4) (DF 4) (SB (SW 4734 0 1 2 0 [7,0,8,2,4,3,9,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 9971 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl138_ok : checkNarSlice certNarTbl 21319 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20506 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22377 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (SB (SW 5193 1 3 2 0 [0,2,4,3,7,1,6,5])) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 3277 2 3 1 0 [1,5,6,0,3,2]))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 9972 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20507 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22964 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10549 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 4845 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl139_ok : checkNarSlice certNarTbl 21321 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20511 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23435 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 471 1 2 0 0 [4,3,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 471 1 2 0 0 [4,3,6]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (SB (SW 4844 0 2 3 0 [2,0,1,3,5,6,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20509 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22666 3 1 0 2 [8,7,9,4,2,3,0,1,6,5]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (SB (SW 3920 1 2 3 0 [0,2,3,4,1,5,8])) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 4529 2 1 3 0 [1,0,2,4,9,8,7]))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl140_ok : checkNarSlice certNarTbl 21323 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20510 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23433 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (DF 4) (SB (SW 10549 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20512 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20515 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (SB (SW 4734 0 1 2 0 [7,0,8,2,4,3,9,5])) (DF 4) (DF 4) (DF 6) (DF 6) (DF 4) (DF 4) (DF 4)) (SB (SW 9974 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl141_ok : checkNarSlice certNarTbl 21325 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20515 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 4846 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20513 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 10987 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (SB (SW 9975 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl142_ok : checkNarSlice certNarTbl 21327 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20514 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DL 9))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 7) (DF 0) (DF 5) (DF 0) (DF 0) (DF 7)) (SB (SW 4847 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20518 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22663 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 5) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 3) (DF 3) (SB (SW 4740 0 2 1 0 [7,1,9,4,5,8,2,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl143_ok : checkNarSlice certNarTbl 21329 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20516 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22376 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (DF 4) (DF 0) (SB (SW 4631 3 1 2 0 [7,8,9,2,6,5,4])) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10887 1 3 2 0 [0,2,3,8,7,9,1,5,6,4]))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20517 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22615 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 10550 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl144_ok : checkNarSlice certNarTbl 21331 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 20521 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 22679 2 1 0 3 [5,4,6,2,3,1,0,9,8,7])) (DG 3 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (DN (SW 711 1 2 0 0 [8,9,5,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 711 1 2 0 0 [8,9,5,6]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20519 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22667 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (SB (SW 5204 1 3 2 0 [0,2,3,8,7,9,1,4])) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 4529 2 1 3 0 [1,0,2,3,9,8,7]))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl145_ok : checkNarSlice certNarTbl 21333 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 20520 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 22673 2 1 0 3 [5,4,6,2,3,1,0,9,8,7])) (DG 3 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 3) (SB (SW 10550 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20522 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20525 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (DF 5)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (SB (SW 4740 0 2 1 0 [7,1,9,4,5,8,2,3])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20525 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 5) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl146_ok : checkNarSlice certNarTbl 21335 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20523 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (DN (SW 10975 2 0 1 0 [9,6,4,5,7,1,0,8,2,3]))))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20524 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (DL 9))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl147_ok : checkNarSlice certNarTbl 21338 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20581 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23436 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 773 3 2 0 0 [5,8,9,4])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (SB (SW 730 1 2 0 0 [8,4,9,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [4,5,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 229 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1))
]
private theorem sl148_ok : checkNarSlice certNarTbl 21340 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20582 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23445 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 3509 0 3 2 0 [3,0,2,7,8,9,4])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (DL 3)))) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 1) (SB (SW 5641 1 0 3 0 [5,3,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 730 1 2 0 0 [8,4,9,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (SB (SW 229 1 2 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl149_ok : checkNarSlice certNarTbl 21341 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20583 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18435 1 2 3 0 [3,4,6,7,5,8,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 773 2 3 0 0 [3,6,7,4])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (SB (SW 792 1 2 0 0 [4,3,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10456 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 1092 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20592 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23418 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 10372 3 0 1 0 [6,9,7,8,5,1,0,4,2,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 461 3 1 0 0 [7,8,2])) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 9976 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl150_ok : checkNarSlice certNarTbl 21342 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20590 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22381 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 7923 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 484 1 3 0 0 [2,4,7])) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 4851 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20591 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22966 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 6744 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 1168 0 2 0 0 [2,0,1,3,3,5])) (DR 4)) (DL 4)) (DG 1 1))) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (SB (SW 10460 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 227 1 3 0 0 [0,2,4])) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 730 1 2 0 0 [8,3,9,6])) (DF 4) (DF 4) (DF 4))
]
private theorem sl151_ok : checkNarSlice certNarTbl 21344 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20595 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23439 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 7877 1 0 2 0 [8,4,2,3,7,0,1,9,5])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 4174 1 0 2 0 [8,4,2,3,7,0,1])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 4)) (DF 1) (SB (SW 786 3 1 0 0 [9,8,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)) (SB (SW 6743 0 2 3 0 [2,0,1,3,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20593 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22669 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 10462 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl152_ok : checkNarSlice certNarTbl 21346 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20594 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 18009 1 0 2 3 [2,3,4,0,1,6,8,7,9])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 773 3 2 0 0 [4,8,9,3])) (DR 4))) (DG 1 1))) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 229 1 2 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0) (DF 0) (DF 1)) (DF 4) (SB (SW 730 1 2 0 0 [8,3,9,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 20598 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23429 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 5) (DF 0) (DF 3)) (SB (SW 461 3 1 0 0 [7,8,2])) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (SB (SW 992 3 1 0 0 [6,9,5,5,3])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl153_ok : checkNarSlice certNarTbl 21348 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20596 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22382 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (SB (SW 484 1 3 0 0 [2,3,7])) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (SB (SW 10457 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 20597 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22980 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 6470 0 2 3 0 [2,1,4,5,6,3,7,9,8])) (DR 3)) (DL 3)) (DG 1 1))) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 227 1 3 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 3885 0 1 2 0 [7,0,1,8,9,5,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl154_ok : checkNarSlice certNarTbl 21350 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20601 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23460 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DN (SW 7880 1 0 2 0 [8,3,2,7,0,1,9,5,4])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 5533 1 0 2 0 [8,3,2,7,0,1,5,4])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 373 1 3 0 0 [5,3,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20599 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22670 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 10459 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl155_ok : checkNarSlice certNarTbl 21352 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20600 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 23449 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (BS 3 (DL 3) (BP 3 (DN (SW 3509 0 2 3 0 [2,0,1,4,5,6,3])) (DR 3))) (DG 1 1))) (DG 0 0)) (DL 2)))) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 229 1 3 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 3) (SB (SW 3885 0 1 2 0 [7,0,1,8,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 730 1 3 0 0 [5,3,6,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl156_ok : checkNarSlice certNarTbl 21354 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20674 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 7) (SB (SW 11243 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 7) (SB (SW 11312 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 9996 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [4,7,5])) (DF 0) (SB (SW 375 2 3 0 0 [4,7,8])) (DF 0) (SB (SW 11318 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10180 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (DF 1))
]
private theorem sl157_ok : checkNarSlice certNarTbl 21355 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20675 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9997 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 448 2 3 0 0 [4,6,8])) (DG 6 1)) (DG 2 0)) (DR 4)) (DG 1 0)) (DG 0 0)) (DL 3)))) (DF 0) (SB (SW 375 2 3 0 0 [4,6,8])) (DF 0) (SB (SW 11319 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DF 6) (DF 1) (DF 1) (DF 6) (SB (SW 11251 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 6) (SB (SW 11291 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10145 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 1))
]
private theorem sl158_ok : checkNarSlice certNarTbl 21356 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20676 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 7) (SB (SW 11281 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 10153 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [3,7,4])) (DF 0) (SB (SW 375 2 3 0 0 [3,7,9])) (DF 0) (SB (SW 11404 2 0 3 0 [3,6,5,7,1,0,2,4,8,9]))) (DF 7) (DF 1) (DF 1) (DF 7) (SB (SW 11278 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10144 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl159_ok : checkNarSlice certNarTbl 21357 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20677 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11243 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11068 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 7) (SB (SW 11314 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 9998 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (SB (SW 11320 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10173 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (DF 1))
]
private theorem sl160_ok : checkNarSlice certNarTbl 21358 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20678 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11312 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10868 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 7) (SB (SW 11245 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 9999 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (SB (SW 11321 0 2 3 0 [3,0,1,2,4,6,7,5,8,9]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10185 2 1 3 0 [1,6,7,0,4,3,5,2,9,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl161_ok : checkNarSlice certNarTbl 21359 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20679 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11291 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11128 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 6 0)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 6) (SB (SW 11252 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 10000 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 8) (DF 0) (SB (SW 11322 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10186 2 1 3 0 [1,5,6,0,4,3,2,9,8,7])) (DF 0) (DF 0) (DF 1))
]
private theorem sl162_ok : checkNarSlice certNarTbl 21360 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20680 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11251 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11074 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10001 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11323 0 2 3 0 [3,0,1,2,5,6,7,4,9,8]))) (DF 7) (DF 1) (DF 1) (DF 7) (SB (SW 11313 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10141 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl163_ok : checkNarSlice certNarTbl 21361 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20681 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11281 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11117 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10152 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11389 3 0 2 0 [4,9,8,2,0,1,3,7,5,6]))) (DF 7) (DF 1) (DF 1) (DF 7) (SB (SW 11284 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10140 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl164_ok : checkNarSlice certNarTbl 21362 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20682 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 9 1) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11278 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10962 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DR 9)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 9) (SB (SW 11287 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 10155 2 0 3 0 [3,6,5,1,0,2,4,9,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11388 3 0 2 0 [4,8,7,9,2,0,1,3,5,6]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10149 2 1 3 0 [1,5,6,0,3,4,2,9,8,7])) (DF 0) (DF 0) (DF 1))
]
private theorem sl165_ok : checkNarSlice certNarTbl 21363 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20685 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 20732 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9669 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (SB (SW 11315 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10150 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 1)) (SB (SW 10024 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11240 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (SB (SW 10002 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11241 3 0 2 0 [4,8,7,9,2,0,1,3,6,5]))),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20686 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20733 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9671 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4))
]
private theorem sl166_ok : checkNarSlice certNarTbl 21364 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20683 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 6) (SB (SW 11316 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10182 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 4) (DF 6) (SB (SW 11240 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 10004 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [3,6,4])) (DF 0) (SB (SW 375 2 3 0 0 [3,6,8])) (DF 0) (SB (SW 11325 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])))
]
private theorem sl167_ok : checkNarSlice certNarTbl 21366 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20684 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11240 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10893 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DG 6 0)) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 6) (SB (SW 11317 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10175 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 1)) (SB (SW 10003 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11324 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])))
]
private theorem sl168_ok : checkNarSlice certNarTbl 21367 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20687 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 3 (BP 3 (DG 3 1) (DN (SW 13679 0 1 2 3 [0,1,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 10005 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11242 3 0 2 0 [3,8,7,9,2,0,1,6,4,5]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10136 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 1)) (SB (SW 10025 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11248 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (SB (SW 1074 3 1 0 0 [6,9,8,5,3])) (DF 1) (DF 1) (SB (SW 405 1 3 0 0 [5,3,6])) (SB (SW 11238 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20688 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20734 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 833 0 1 0 0 [4,1,0,5,2])) (DF 1) (DF 1) (DF 6) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl169_ok : checkNarSlice certNarTbl 21368 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20689 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (BS 3 (DG 6 0) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 10007 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 448 3 2 0 0 [3,9,5])) (DR 3)) (DL 3)) (DG 5 0)) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (SB (SW 375 3 2 0 0 [3,9,5])) (DF 0) (SB (SW 11327 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10146 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 6) (SB (SW 11248 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 6) (SB (SW 11292 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl170_ok : checkNarSlice certNarTbl 21370 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20690 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 3 (DG 6 0) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11248 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10892 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DG 6 0)) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 10006 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11326 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10142 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 6) (SB (SW 11293 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20732 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1071 2 1 0 0 [1,5,0,3,2])) (DF 0) (DF 0) (DF 1)) (SB (SW 1071 2 1 0 0 [9,6,8,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 888 0 2 0 0 [2,0,1,3,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 4) (DF 0) (DF 3))
]
private theorem sl171_ok : checkNarSlice certNarTbl 21371 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20733 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 4) (DF 0) (DF 3)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 13679 0 1 2 3 [0,1,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 2688 0 2 3 0 [2,0,1,5,6,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 3105 2 1 3 0 [1,4,0,3,9,7])) (DF 0) (DF 0) (DF 1)) (SB (SW 4878 0 1 2 0 [7,0,1,8,3,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 405 1 3 0 0 [5,3,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20734 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl172_ok : checkNarSlice certNarTbl 21373 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20691 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11245 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11070 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11314 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10869 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10008 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11328 0 3 2 0 [3,0,2,1,5,8,9,4,6,7]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10615 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl173_ok : checkNarSlice certNarTbl 21376 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20692 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11252 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11075 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11313 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11129 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10009 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11329 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10618 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 1))
]
private theorem sl174_ok : checkNarSlice certNarTbl 21377 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20695 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11287 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11123 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11284 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10966 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 5))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10646 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11387 2 0 3 0 [3,6,5,7,1,0,2,4,8,9]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10623 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 1))
]
private theorem sl175_ok : checkNarSlice certNarTbl 21378 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20703 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11315 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11060 3 0 1 0 [6,9,7,8,5,1,0,4,2,3]))) (DG 4 0))) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10605 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 1)) (SB (SW 10026 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11335 0 1 2 0 [7,0,1,8,2,4,3,9,5,6]))) (SB (SW 10010 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11244 3 0 2 0 [4,8,7,9,2,0,1,3,6,5]))),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20704 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 10977 3 0 1 0 [6,9,7,8,5,1,0,4,2,3]))))) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl176_ok : checkNarSlice certNarTbl 21379 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20705 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11316 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11189 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DR 6)) (DG 4 0))) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10613 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 4) (DF 6) (SB (SW 11335 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 10012 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11331 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])))
]
private theorem sl177_ok : checkNarSlice certNarTbl 21381 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20706 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11317 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11190 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0))) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11335 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10895 0 1 2 0 [7,0,1,8,2,4,3,9,5,6]))) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 7))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10617 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 1)) (SB (SW 10011 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11330 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])))
]
private theorem sl178_ok : checkNarSlice certNarTbl 21382 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20710 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11238 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 10871 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (DG 3 0))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10013 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11332 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10608 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1)) (SB (SW 10027 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11249 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20712 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 10976 3 0 1 0 [6,9,7,8,4,1,0,5,3,2]))))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl179_ok : checkNarSlice certNarTbl 21383 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20713 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11292 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10872 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DR 6)) (DG 3 0))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10015 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (SB (SW 11334 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10614 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 3) (DF 3) (DF 6) (SB (SW 11249 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3))
]
private theorem sl180_ok : checkNarSlice certNarTbl 21385 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20714 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 11249 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10894 0 1 2 0 [7,0,1,8,2,3,9,4,5,6]))) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 11293 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 10873 0 1 3 0 [4,1,0,5,2,3,6,7,8,9]))) (DG 3 0))) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10014 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11333 0 2 3 0 [2,0,1,4,5,6,3,7,9,8]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10620 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl181_ok : checkNarSlice certNarTbl 21386 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20726 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 2174 0 3 1 0 [5,6,8,3]))) (DG 4 0))) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 724 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 1)) (SB (SW 724 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 2689 0 2 3 0 [2,0,1,5,6,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20727 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (DL 6))) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl182_ok : checkNarSlice certNarTbl 21387 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20728 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 2174 0 1 3 0 [4,5,3,9]))) (DG 3 0))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (SB (SW 574 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 2462 1 3 2 0 [0,3,7,9,1])) (DF 0) (DF 0) (DF 1)) (SB (SW 3656 0 1 2 0 [7,0,1,8,3,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20729 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (DL 6))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl183_ok : checkNarSlice certNarTbl 21389 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20778 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22307 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 4611 0 1 2 0 [2,0,1,3,5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 4611 0 1 3 0 [1,0,2,3,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5621 3 2 0 0 [5,8,9,4,6,3,2,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10597 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10630 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 21391 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20779 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22356 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 10634 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 3327 0 1 3 0 [1,0,2,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 4289 2 3 0 0 [4,7,6,8,3,2,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3123 1 2 3 0 [0,3,4,5,1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10631 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0))
]
private theorem sl185_ok : checkNarSlice certNarTbl 21392 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20780 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22353 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 10641 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 722 1 3 0 0 [6,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 4280 2 3 0 0 [4,6,7,9,8,3,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 3 0 0 [0,0,5,2,8])) (DF 0))
]
private theorem sl186_ok : checkNarSlice certNarTbl 21393 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20781 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22361 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (DG 6 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 5005 3 1 0 0 [6,9,5,4,3,2,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 722 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 10639 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 3747 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 2 3 0 0 [1,1,6,2,7])) (DF 0))
]
private theorem sl187_ok : checkNarSlice certNarTbl 21394 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20785 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20794 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 20815 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 22452 1 2 0 3 [4,3,5,6,7,0,1,2,8,9]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (SB (SW 4611 0 1 2 0 [2,0,1,3,5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 10634 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2)) (SB (SW 6242 0 1 3 0 [1,0,2,3,4,5,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10621 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10599 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10633 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0))
]
private theorem sl188_ok : checkNarSlice certNarTbl 21395 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20786 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20795 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 21029 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DN (SW 22451 1 2 3 0 [4,5,3,6,7,9,8,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (SB (SW 4611 0 1 2 0 [2,0,1,3,5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 10641 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2)) (SB (SW 5624 1 0 3 0 [6,4,3,0,1,2,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 8020 2 3 0 0 [4,6,7,5,9,8,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5619 1 2 3 0 [0,3,4,5,1,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10632 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0))
]
private theorem sl189_ok : checkNarSlice certNarTbl 21396 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20787 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20796 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 20796 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 22453 1 2 0 3 [4,3,5,6,0,1,2,8,9,7]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 5624 1 0 3 0 [5,4,3,0,1,2,6,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5624 2 3 0 0 [4,5,6,9,8,7,3,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5621 2 1 0 0 [9,6,5,8,3,7,1,2])) (DF 2) (DF 2) (DF 6) (DF 2) (SB (SW 10639 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2)) (DF 0) (SB (SW 5621 1 2 3 0 [0,3,4,1,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10639 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0))
]
private theorem sl190_ok : checkNarSlice certNarTbl 21397 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20794 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22452 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,5,4,9,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 472 1 0 0 0 [5,3,2]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0)))))))) (DF 2)) (SB (SW 5773 0 1 3 0 [6,1,0,2,3,4,5,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10622 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10636 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0))
]
private theorem sl191_ok : checkNarSlice certNarTbl 21398 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20795 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22451 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4167 2 1 0 0 [9,7,6,5,3,8,2]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 472 1 0 0 0 [5,3,2]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0)))))))) (DF 2)) (SB (SW 3130 1 0 3 0 [6,4,3,5,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 954 2 3 0 0 [4,4,6,7,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3126 1 2 3 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,5,8])) (DF 0))
]
private theorem sl192_ok : checkNarSlice certNarTbl 21399 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20796 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22453 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10383 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 712 1 0 0 0 [8,7,0,2]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0)))))))) (DF 2)) (SB (SW 5625 1 0 3 0 [5,4,3,0,1,2,6,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 954 2 3 0 0 [4,4,5,6,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4277 1 2 3 0 [0,3,4,1,6,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 2 3 0 0 [1,6,7])) (DF 0))
]
private theorem sl193_ok : checkNarSlice certNarTbl 21400 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20788 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22407 1 2 3 0 [4,5,3,7,6,8,9,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10600 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8039 1 2 3 0 [0,3,4,5,1,6,2,8,9])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20789 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22404 1 2 3 0 [4,5,3,6,7,9,8,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 4283 2 3 0 0 [4,6,7,8,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10637 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0))
]
private theorem sl194_ok : checkNarSlice certNarTbl 21401 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20790 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22434 2 1 3 0 [5,6,4,3,9,8,7,1,0,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10640 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20791 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22445 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (SB (SW 10634 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5620 1 2 3 0 [0,3,4,5,1,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10638 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0))
]
private theorem sl195_ok : checkNarSlice certNarTbl 21403 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20792 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22442 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (SB (SW 10641 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5626 2 3 0 0 [4,6,7,9,8,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 3 0 0 [0,5,2,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20793 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22446 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10639 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 2 3 0 0 [1,6,2,7])) (DF 0))
]
private theorem sl196_ok : checkNarSlice certNarTbl 21405 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20797 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20806 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 5592 1 2 0 0 [8,5,4,9,7,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 4383 0 3 1 0 [6,1,2,9,8,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 7712 3 2 0 0 [5,8,9,4,7,6,3,2,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10184 3 1 2 0 [2,8,9,0,5,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20798 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20807 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 10591 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 3328 0 1 3 0 [1,0,2,4,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2343 3 0 2 0 [5,8,3,0,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10148 3 2 1 0 [2,8,9,1,7,6,0,5,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl197_ok : checkNarSlice certNarTbl 21407 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20799 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20808 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 3328 0 1 3 0 [1,0,2,4,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3328 0 2 3 0 [0,1,2,5,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1074 2 1 0 0 [9,6,5,8,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 10135 3 2 1 0 [2,7,9,8,1,6,5,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20806 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 744 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 744 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 7971 3 1 2 0 [2,8,0,5,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl198_ok : checkNarSlice certNarTbl 21409 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20807 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1071 3 1 0 0 [7,9,6,5,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2431 3 0 2 0 [5,8,3,0,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1071 3 1 0 0 [2,8,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20808 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 3316 3 1 0 0 [9,8,7,4,2,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 744 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 4173 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl199_ok : checkNarSlice certNarTbl 21411 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20800 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11081 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2505 0 1 3 0 [6,1,0,2,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3140 2 0 3 0 [4,6,7,3,0,2])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10603 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20801 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11093 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2569 0 1 3 0 [1,0,2,4,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10602 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl200_ok : checkNarSlice certNarTbl 21413 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20802 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11090 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2569 0 1 3 0 [1,0,2,4,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10606 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20803 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 746 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 746 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 723 1 3 0 0 [0,3,5,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl201_ok : checkNarSlice certNarTbl 21415 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20804 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (SB (SW 724 1 3 0 0 [6,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3142 2 3 0 0 [4,7,8,3,2,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20805 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3329 0 1 3 0 [1,0,2,3,4,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 724 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3933 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl202_ok : checkNarSlice certNarTbl 21417 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20809 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22389 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 4591 3 1 0 0 [9,8,7,4,3,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4271 1 3 2 0 [0,2,4,3,8,7,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3157 1 3 2 0 [0,4,3,7,9,1])) (DF 0)) (DF 4) (DF 4) (SB (SW 1336 1 0 0 0 [8,8,4,2,7,0])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (SB (SW 10339 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl203_ok : checkNarSlice certNarTbl 21419 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20811 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22306 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 5634 3 1 0 0 [6,8,7,3,2,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10598 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8038 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0)) (SB (SW 10599 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (SB (SW 5619 3 2 0 0 [4,8,9,7,3,5,2,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl204_ok : checkNarSlice certNarTbl 21420 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20812 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22355 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 6902 3 1 0 0 [6,9,8,7,4,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2472 1 2 3 0 [0,3,4,1,7])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10633 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (DF 4)) (SB (SW 3749 3 0 2 0 [4,8,7,2,0,3,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl205_ok : checkNarSlice certNarTbl 21421 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20815 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22452 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,4,3,9,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [8,4,3,9,6]))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0)))))))) (DF 4)) (SB (SW 3313 3 1 0 0 [9,8,7,4,3,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,4,7])) (DF 0)) (SB (SW 8037 2 0 3 0 [3,5,6,2,1,0,4,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20813 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22406 1 2 3 0 [3,4,2,6,5,8,9,7,0,1]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6258 1 2 3 0 [2,3,4,5,6,8,9,7])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl206_ok : checkNarSlice certNarTbl 21422 sl206 = true := rfl

private def sl207 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20814 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22444 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [2,4,8,7])) (DF 0)) (DF 4) (SB (SW 10633 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20810 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20818 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 2862 3 0 1 0 [6,7,5,1,0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10601 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 1336 1 0 0 0 [8,8,4,2,7,0])) (DF 4) (DF 4) (DF 7) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 2343 3 0 2 0 [4,7,2,0,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl207_ok : checkNarSlice certNarTbl 21424 sl207 = true := rfl

private def sl208 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20818 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 4186 3 0 1 0 [6,7,5,1,0,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4602 3 2 1 0 [7,9,8,6,5,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 2431 3 0 2 0 [4,7,2,0,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20816 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 7) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11080 1 2 0 0 [8,4,3,2,9,6,5,7,0,1]))) (DG 1 0))) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 4308 3 0 1 0 [6,7,5,1,0,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10604 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 4292 2 0 3 0 [3,5,6,2,0,4,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl208_ok : checkNarSlice certNarTbl 21426 sl208 = true := rfl

private def sl209 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20817 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4)) (SB (SW 4371 0 1 3 0 [5,1,0,3,4,7,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 724 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 2901 3 0 2 0 [4,8,7,2,0,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20819 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17059 1 3 2 0 [5,4,3,8,9,6,0,2,1])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 6903 3 2 0 0 [5,8,9,7,6,3,2,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 3 2 0 0 [5,8,9,4,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 5703 3 1 0 0 [7,9,8,5,4,3,6,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0))
]
private theorem sl209_ok : checkNarSlice certNarTbl 21428 sl209 = true := rfl

private def sl210 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20820 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23010 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1)) (DG 6 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 688 2 3 0 0 [4,5,6,8])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10591 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 5645 1 0 3 0 [5,3,0,1,2,6,7,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 2776 3 2 1 0 [2,7,9,1,6,0])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5642 1 2 3 0 [0,4,1,5,6,2,8,7])) (DF 0))
]
private theorem sl210_ok : checkNarSlice certNarTbl 21430 sl210 = true := rfl

private def sl211 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20821 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22960 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1)) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (SB (SW 688 2 3 0 0 [3,6,7,9])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 5592 2 3 0 0 [3,6,7,4,9,8,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 5643 1 2 0 0 [9,3,6,7,5,8,0,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10647 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 688 2 3 0 0 [1,5,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0))
]
private theorem sl211_ok : checkNarSlice certNarTbl 21431 sl211 = true := rfl

private def sl212 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20828 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20845 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 20856 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 17110 1 2 0 3 [4,3,5,6,7,0,1,2,8])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 10051 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 1091 0 3 0 0 [3,0,2,5,8])) (DR 5))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 722 1 2 0 0 [8,5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10931 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0))
]
private theorem sl212_ok : checkNarSlice certNarTbl 21432 sl212 = true := rfl

private def sl213 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20829 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20846 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21601 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DN (SW 23006 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 2) (SB (SW 3327 0 1 2 0 [2,0,1,5,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 5703 2 1 0 0 [9,7,6,4,5,3,8,2])) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10649 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 10044 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0) (DF 0) (SB (SW 1862 0 3 0 0 [3,3,0,2,5,5,8])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4278 1 2 3 0 [0,3,4,5,6,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10644 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0))
]
private theorem sl213_ok : checkNarSlice certNarTbl 21433 sl213 = true := rfl

private def sl214 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20830 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20847 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 20850 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DN (SW 23013 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 4612 3 2 0 0 [8,9,7,6,5,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 8 0)) (BP 3 (DN (SW 5593 2 3 0 0 [4,5,6,8,7,3,1,2])) (DG 8 0))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10656 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 4289 1 2 0 0 [8,4,3,6,7,1,2])) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2)) (DF 0) (SB (SW 4280 1 2 3 0 [0,3,4,5,6,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10647 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0))
]
private theorem sl214_ok : checkNarSlice certNarTbl 21434 sl214 = true := rfl

private def sl215 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20831 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20848 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 20862 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DN (SW 18506 1 0 3 2 [3,4,0,2,1,8,6,5,7])))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))))) (SB (SW 4612 0 2 3 0 [0,1,2,5,6,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 1091 0 3 0 0 [3,0,2,4,8])) (DR 4))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5005 2 1 0 0 [9,7,8,4,3,1,0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 5645 1 0 2 0 [8,3,0,2,1,9,5,7])) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 10669 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4959 2 1 3 0 [1,5,6,0,3,4,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5644 1 3 2 0 [0,4,2,8,9,1,6,5])) (DF 0))
]
private theorem sl215_ok : checkNarSlice certNarTbl 21435 sl215 = true := rfl

private def sl216 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20832 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20849 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21030 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])) (DN (SW 17112 1 2 3 0 [3,4,6,7,5,8,0,1,2])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (SB (SW 6904 2 3 0 0 [3,6,7,5,4,9,8,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 7998 2 3 0 0 [3,6,7,4,9,8,1,2,0])) (DR 4))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 722 1 2 0 0 [9,4,3,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 5643 1 2 0 0 [9,3,6,7,5,8,0,2])) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10654 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 3749 2 3 1 0 [1,5,7,2,8,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0))
]
private theorem sl216_ok : checkNarSlice certNarTbl 21436 sl216 = true := rfl

private def sl217 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20845 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17110 1 2 0 3 [4,3,5,6,7,0,1,2,8])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 5526 1 2 0 0 [8,5,4,3,9,6,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 786 3 1 0 0 [9,8,5,4])) (DF 1) (DF 1) (DF 1)) (SB (SW 6931 2 0 3 0 [4,6,7,3,0,2,5,9,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0))
]
private theorem sl217_ok : checkNarSlice certNarTbl 21437 sl217 = true := rfl

private def sl218 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20846 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23006 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4300 2 1 0 0 [9,6,5,3,8,0,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [6,5,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 924 2 3 0 0 [4,6,7,5,9])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4279 1 2 3 0 [0,3,4,5,6,2,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,5,8])) (DF 0))
]
private theorem sl218_ok : checkNarSlice certNarTbl 21438 sl218 = true := rfl

private def sl219 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20847 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23013 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10406 1 2 0 0 [8,4,3,9,5,6,7,0,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 712 1 0 0 0 [8,7,0,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 718 3 1 0 0 [6,9,8,5])) (DF 1) (DF 1) (DF 1)) (SB (SW 4596 3 2 0 0 [8,9,7,6,5,1,0])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4281 1 2 3 0 [0,3,4,5,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 718 3 1 0 0 [2,7,8,0])) (DF 0))
]
private theorem sl219_ok : checkNarSlice certNarTbl 21439 sl219 = true := rfl

private def sl220 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20848 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18506 1 0 3 2 [3,4,0,2,1,8,6,5,7])) (DG 2 1))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,4,9,9,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 472 1 0 0 0 [4,3,2])) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1)))))))) (DF 2)) (SB (SW 5774 0 2 3 0 [3,0,1,2,5,6,4,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [6,4,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3159 1 3 2 0 [0,4,9,1,6,5])) (DF 0))
]
private theorem sl220_ok : checkNarSlice certNarTbl 21440 sl220 = true := rfl

private def sl221 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20849 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17112 1 2 3 0 [3,4,6,7,5,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10386 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 792 2 0 0 0 [7,5,1,2])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)))))))) (DF 2)) (SB (SW 6907 2 0 3 0 [3,6,5,7,1,0,2,4,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10658 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2779 2 3 1 0 [1,5,7,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,4,8])) (DF 0))
]
private theorem sl221_ok : checkNarSlice certNarTbl 21441 sl221 = true := rfl

private def sl222 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20850 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23013 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,4,9,9,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 712 1 0 0 0 [8,7,0,2])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)))))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [6,4,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 4962 2 0 3 0 [3,6,5,1,0,2,4,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3139 1 2 3 0 [0,3,4,5,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,4,7])) (DF 0))
]
private theorem sl222_ok : checkNarSlice certNarTbl 21442 sl222 = true := rfl

private def sl223 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20833 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22639 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10932 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20834 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22989 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10652 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 4965 2 3 0 0 [4,6,7,5,8,3,1,0])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10645 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0))
]
private theorem sl223_ok : checkNarSlice certNarTbl 21443 sl223 = true := rfl

private def sl224 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 20835 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22635 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10657 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8042 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20836 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22654 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 8080 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2775 2 1 3 0 [1,5,6,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3161 1 2 3 0 [0,1,5,7,8,9])) (DF 0))
]
private theorem sl224_ok : checkNarSlice certNarTbl 21445 sl224 = true := rfl

private def sl225 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20837 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22762 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 8047 1 3 0 0 [6,3,4,7,9,8,5,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20838 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22632 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10660 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0))
]
private theorem sl225_ok : checkNarSlice certNarTbl 21447 sl225 = true := rfl

private def sl226 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20839 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22996 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 4683 2 0 3 0 [4,6,7,3,1,0,2,5])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0))
]
private theorem sl226_ok : checkNarSlice certNarTbl 21449 sl226 = true := rfl

private def sl227 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20840 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22993 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 10045 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 1337 2 3 0 0 [4,4,6,7,5,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5703 2 1 0 0 [9,7,6,4,5,3,8,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [6,5,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 3 0 0 [0,5,2,8])) (DF 0))
]
private theorem sl227_ok : checkNarSlice certNarTbl 21450 sl227 = true := rfl

private def sl228 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20841 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23012 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 4365 0 2 3 0 [3,4,5,6,7,9,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 5646 1 0 3 0 [5,3,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1002 1 2 0 0 [8,8,4,9,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3162 1 2 3 0 [0,1,6,2,8,7])) (DF 0))
]
private theorem sl228_ok : checkNarSlice certNarTbl 21451 sl228 = true := rfl

private def sl229 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20842 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23620 1 3 0 2 [4,3,8,9,0,2,1,6,7,5])) (DG 2 1))) (DG 1 1)) (DG 6 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 6 0) (DG 1 1)) (DG 6 1))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 7695 0 3 2 0 [3,0,2,4,8,9,5,7,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5645 1 0 2 0 [8,3,0,2,1,9,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [6,4,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 3748 2 1 3 0 [1,5,6,0,3,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5647 1 3 2 0 [0,4,2,8,9,1,6,5])) (DF 0))
]
private theorem sl229_ok : checkNarSlice certNarTbl 21452 sl229 = true := rfl

private def sl230 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20843 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23000 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 9) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 4523 3 0 2 0 [4,9,8,0,3,7,6])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5643 1 2 0 0 [9,3,6,7,5,8,0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10664 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 3 0 0 [0,4,2,8])) (DF 0))
]
private theorem sl230_ok : checkNarSlice certNarTbl 21453 sl230 = true := rfl

private def sl231 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20844 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23004 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 5594 2 0 3 0 [3,6,5,0,2,4,9,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 10647 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 3 0 0 [0,4,2,7])) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20853 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22976 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10384 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 10048 2 3 0 0 [3,6,5,4,9,8,7,2,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl231_ok : checkNarSlice certNarTbl 21454 sl231 = true := rfl

private def sl232 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20851 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22352 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10635 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0)) (SB (SW 722 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 4278 3 2 0 0 [4,8,9,7,6,2,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl232_ok : checkNarSlice certNarTbl 21456 sl232 = true := rfl

private def sl233 : List NarTree := [
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20852 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22955 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (SB (SW 10041 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 3 2 0 0 [4,8,9,3,6])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 5703 3 1 0 0 [6,9,8,4,3,2,5,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4))
]
private theorem sl233_ok : checkNarSlice certNarTbl 21457 sl233 = true := rfl

private def sl234 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20856 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 17110 1 2 3 0 [3,4,2,6,5,8,9,7,0])) (DG 4 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4170 1 2 0 0 [8,4,3,2,9,5,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3069 1 2 0 0 [8,4,3,2,9,7])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)))))))) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 786 3 1 0 0 [9,8,4,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,4,7])) (DF 0)) (SB (SW 6932 2 0 3 0 [3,5,6,2,0,4,9,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl234_ok : checkNarSlice certNarTbl 21458 sl234 = true := rfl

private def sl235 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20854 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22630 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 8710 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20855 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22995 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 740 0 3 0 0 [2,4,7,8])) (DR 4))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [2,4,8,7])) (DF 0)) (DF 4) (SB (SW 1002 1 2 0 0 [8,8,3,9,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl235_ok : checkNarSlice certNarTbl 21459 sl235 = true := rfl

private def sl236 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20859 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23454 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))))) (SB (SW 4157 3 2 0 0 [3,9,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2309 2 3 1 0 [1,4,6,7,0])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4299 1 3 2 0 [0,3,7,9,1,6,4])) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 992 3 1 0 0 [6,9,5,5,3])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 20857 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22354 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 3 0)) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))))) (SB (SW 722 3 2 0 0 [3,8,9,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4957 2 3 1 0 [1,4,6,5,9,7,8,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8040 1 3 2 0 [0,2,3,8,7,9,1,6,4])) (DF 0)) (SB (SW 4959 2 1 0 0 [9,6,5,8,3,2,7,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 10632 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl236_ok : checkNarSlice certNarTbl 21461 sl236 = true := rfl

private def sl237 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 20858 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23007 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))))) (SB (SW 688 3 2 0 0 [3,8,9,5])) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4358 0 2 3 0 [2,0,1,5,3,7,8])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8043 1 3 2 0 [0,2,3,8,7,9,1,5,6])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 5644 1 0 2 0 [8,2,7,0,1,9,5,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl237_ok : checkNarSlice certNarTbl 21463 sl237 = true := rfl

private def sl238 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20862 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 18506 1 3 0 2 [3,2,8,7,9,0,5,6,4])) (DG 3 1))) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,3,9,9,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [8,3,9,9,5])) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1)))))))) (DF 3)) (SB (SW 4596 3 2 0 0 [8,9,7,6,5,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,3,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,3,7])) (DF 0)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [5,3,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl238_ok : checkNarSlice certNarTbl 21464 sl238 = true := rfl

private def sl239 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20860 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22633 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3161 1 2 3 0 [0,1,4,6,8,9])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 8081 1 0 3 0 [5,2,3,4,1,6,8,7,9])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 20861 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 18448 1 3 0 2 [3,2,8,7,9,0,1,5,6])) (DG 3 1))) (DG 1 1)) (DG 5 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (DG 5 1))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (BS 3 (DL 3) (BP 3 (DN (SW 740 0 3 0 0 [2,3,7,8])) (DR 3))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [2,3,8,7])) (DF 0)) (DF 3) (SB (SW 5644 1 0 2 0 [8,2,7,0,1,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 730 1 3 0 0 [5,3,6,9])) (DF 1) (DF 1) (DF 1))
]
private theorem sl239_ok : checkNarSlice certNarTbl 21465 sl239 = true := rfl

private def sl240 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20904 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20916 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 5 0) (BP 3 (DN (SW 20917 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 21020 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 20940 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23492 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 21028 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23634 1 0 3 2 [3,5,4,0,2,1,8,9,6,7]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 11899 0 1 2 3 [0,1,2,3,4,5,6]))))))))))) (DF 2) (SB (SW 5624 1 0 2 0 [8,5,3,0,2,1,9,7])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 10649 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2)) (DF 1) (SB (SW 6242 0 1 3 0 [1,0,2,3,4,5,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 10931 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1)) (SB (SW 10770 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [3,3,0,1,4,4,6])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 8018 1 3 2 0 [0,3,5,4,2,8,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10648 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0))
]
private theorem sl240_ok : checkNarSlice certNarTbl 21467 sl240 = true := rfl

private def sl241 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20905 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20918 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 20919 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DN (SW 21021 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 20920 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DN (SW 21034 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 21022 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DN (SW 18508 1 0 2 3 [3,4,0,1,2,5,6,8,7]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DN (SW 12317 0 1 2 3 [0,1,2,3,4,5,7,8]))))))))))) (SB (SW 10771 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 8 0)) (BP 3 (DN (SW 1091 0 2 0 0 [3,0,1,4,5])) (DG 8 0))) (DR 4))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 5624 1 0 3 0 [5,4,3,0,1,2,6,9])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 10656 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)) (DF 2) (SB (SW 10621 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 10669 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2)) (DF 0) (SB (SW 8020 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10654 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0))
]
private theorem sl241_ok : checkNarSlice certNarTbl 21468 sl241 = true := rfl

private def sl242 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20916 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21020 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23492 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23634 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 11899 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 10390 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 472 1 2 0 0 [5,4,7]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DN (SW 472 1 0 0 0 [5,3,2]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 770 1 2 0 0 [8,4,9,7])))))))))) (DF 2)) (DF 1) (SB (SW 5773 0 1 3 0 [6,1,0,2,3,4,5,8])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 786 3 1 0 0 [9,8,5,4])) (DF 1)) (SB (SW 10772 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8044 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0))
]
private theorem sl242_ok : checkNarSlice certNarTbl 21469 sl242 = true := rfl

private def sl243 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20917 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21020 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21028 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23634 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 11899 0 1 3 2 [0,2,1,3,5,4,8])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 10930 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DN (SW 472 1 2 0 0 [5,4,7]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DN (SW 472 1 0 0 0 [5,3,2]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 774 0 1 0 0 [8,2,0,3])))))))))) (DF 2)) (DF 1) (SB (SW 3130 1 0 3 0 [6,4,3,5,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 373 1 3 0 0 [6,5,9])) (DF 1)) (SB (SW 5775 0 2 3 0 [3,0,1,2,6,5,8,9])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 8019 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,5,8])) (DF 0))
]
private theorem sl243_ok : checkNarSlice certNarTbl 21470 sl243 = true := rfl

private def sl244 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20918 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21021 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21034 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18508 1 0 2 3 [3,4,0,1,2,5,6,8,7])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12317 0 1 2 3 [0,1,2,3,4,5,7,8])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 10408 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DN (SW 712 1 2 0 0 [8,9,5,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 712 1 0 0 0 [8,7,0,2])) (DN (SW 712 1 0 0 0 [8,7,0,2]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 774 0 1 0 0 [7,2,0,3])))))))))) (DF 2)) (DF 1) (SB (SW 5625 1 0 3 0 [5,4,3,0,1,2,6,8])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 718 3 1 0 0 [6,9,8,5])) (DF 1)) (SB (SW 10773 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 8021 1 2 3 0 [0,3,4,1,5,6,2,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 718 3 1 0 0 [2,7,8,0])) (DF 0))
]
private theorem sl244_ok : checkNarSlice certNarTbl 21471 sl244 = true := rfl

private def sl245 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20919 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21021 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21022 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18508 1 0 3 2 [3,4,0,2,1,8,9,6,5])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DN (SW 12317 0 1 3 2 [0,2,1,3,4,8,5,6])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DN (SW 10394 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DN (SW 712 1 2 0 0 [8,9,6,7]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 0 0 0 [4,3,2])) (DN (SW 472 1 0 0 0 [4,3,2]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (DN (SW 2526 1 0 2 0 [8,3,2,1,9])))))))))) (DF 2)) (SB (SW 10774 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 10622 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 373 1 3 0 0 [6,4,9])) (DF 1)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10658 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0))
]
private theorem sl245_ok : checkNarSlice certNarTbl 21472 sl245 = true := rfl

private def sl246 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20920 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21022 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21034 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18508 1 3 2 0 [4,3,8,9,7,6,5,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12317 3 1 2 0 [8,9,7,4,3,6,2,0])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10392 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DN (SW 5539 1 2 0 0 [8,4,3,9,5,7,0,2]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 712 1 0 0 0 [8,7,0,2])) (DN (SW 712 1 0 0 0 [8,7,0,2]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DN (SW 2528 1 0 2 0 [8,7,0,2,9])))))))))) (DF 2)) (DF 1) (SB (SW 954 1 3 0 0 [6,6,3,4,8])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 373 1 3 0 0 [6,4,9])) (DF 1)) (SB (SW 10783 2 0 3 0 [3,6,5,1,0,2,4,9,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 8037 1 2 3 0 [0,3,4,1,6,5,2,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,4,7])) (DF 0))
]
private theorem sl246_ok : checkNarSlice certNarTbl 21473 sl246 = true := rfl

private def sl247 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20906 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20954 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22692 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16433 3 1 2 0 [8,9,5,4,3,6,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1)))))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 10932 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5622 1 2 3 0 [0,3,4,5,1,6,2,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8047 1 3 2 0 [0,3,5,2,8,9,1,7,6])) (DF 0))
]
private theorem sl247_ok : checkNarSlice certNarTbl 21474 sl247 = true := rfl

private def sl248 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20907 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20953 0 1 3 2 [0,2,1,3,5,4,8,9,6,7]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 20985 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23575 1 3 0 2 [5,3,4,8,9,0,2,1,6,7]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1)))))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 10652 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1)) (SB (SW 10775 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10650 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0))
]
private theorem sl248_ok : checkNarSlice certNarTbl 21475 sl248 = true := rfl

private def sl249 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 20908 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20956 0 1 3 2 [0,2,1,3,4,7,8,9,5,6]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 20994 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12304 3 1 0 2 [8,7,9,3,2,0,1,6]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0)))))))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 10657 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10655 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0))
]
private theorem sl249_ok : checkNarSlice certNarTbl 21476 sl249 = true := rfl

private def sl250 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20909 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20955 0 1 3 2 [0,2,1,3,4,8,9,5,6,7]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 20958 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16440 3 1 2 0 [8,9,4,3,6,5,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1)))))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 8080 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DF 1)) (DF 0) (SB (SW 4283 1 3 2 0 [0,3,4,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8047 1 3 2 0 [0,3,4,2,8,9,1,7,5])) (DF 0))
]
private theorem sl250_ok : checkNarSlice certNarTbl 21477 sl250 = true := rfl

private def sl251 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20910 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20957 0 1 3 2 [0,2,1,4,3,7,8,9,5,6]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21032 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22758 3 1 2 0 [8,9,7,4,3,6,5,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1)))))))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 10660 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8081 1 2 3 0 [0,3,4,1,5,2,8,9,7])) (DF 0))
]
private theorem sl251_ok : checkNarSlice certNarTbl 21478 sl251 = true := rfl

private def sl252 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20911 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21003 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23188 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23617 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1)))))))))) (DF 2) (SB (SW 10649 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 792 1 3 0 0 [4,5,8,9])) (DF 1)) (DF 8) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [3,3,0,1,4,4,6])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5623 1 2 3 0 [0,3,4,5,1,6,8,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10653 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0))
]
private theorem sl252_ok : checkNarSlice certNarTbl 21479 sl252 = true := rfl

private def sl253 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20912 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 21002 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21013 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23618 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1)))))))))) (SB (SW 10776 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 1091 0 2 0 0 [3,0,1,4,6])) (DG 2 1))) (DR 4))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10931 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 730 1 3 0 0 [6,5,7,9])) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 3 0 0 [0,5,2,8])) (DF 0))
]
private theorem sl253_ok : checkNarSlice certNarTbl 21480 sl253 = true := rfl

private def sl254 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 20913 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21005 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21019 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18507 1 0 2 3 [3,4,0,1,2,6,8,7,9])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1)))))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 1091 0 2 0 0 [3,0,1,4,5])) (DG 2 1))) (DR 4))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 5646 1 0 3 0 [5,3,1,2,6,8,7,9])) (DF 1)) (DF 2) (SB (SW 10669 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4303 1 2 3 0 [0,4,1,6,2,8,7])) (DF 0))
]
private theorem sl254_ok : checkNarSlice certNarTbl 21481 sl254 = true := rfl

private def sl255 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20914 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21004 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21007 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18456 1 3 0 2 [4,3,8,9,0,2,1,6,5])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1)))))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 5727 0 2 3 0 [3,0,1,2,6,4,9,8])) (DG 2 1))) (DG 6 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10656 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 730 1 3 0 0 [6,4,7,9])) (DF 1)) (DF 0) (SB (SW 5626 1 3 2 0 [0,3,4,8,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10664 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0))
]
private theorem sl255_ok : checkNarSlice certNarTbl 21482 sl255 = true := rfl

private def sl256 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20915 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21006 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21033 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18450 1 3 2 0 [4,3,8,9,7,5,0,2,1])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1)))))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 740 2 3 0 0 [3,4,9,8])) (DG 2 1))) (DR 3))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1)) (DF 2) (SB (SW 10654 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 3 0 0 [0,4,2,7])) (DF 0))
]
private theorem sl256_ok : checkNarSlice certNarTbl 21483 sl256 = true := rfl

private def sl257 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20921 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20933 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 7998 1 2 0 0 [8,5,4,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 4383 0 3 1 0 [6,1,2,9,8,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (SB (SW 5780 0 2 3 0 [3,0,1,2,4,7,9,8])) (DF 0) (DF 0) (SB (SW 721 3 0 0 0 [5,3,3,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2343 3 2 1 0 [2,9,1,6,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl257_ok : checkNarSlice certNarTbl 21484 sl257 = true := rfl

private def sl258 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20901 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2590 0 2 3 0 [1,2,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 1091 0 2 0 0 [8,2,1,9,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 3328 0 1 3 0 [1,0,2,4,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (SB (SW 2860 3 0 2 0 [5,8,9,3,0,4])) (DF 0) (DF 0) (SB (SW 721 3 0 0 0 [5,3,3,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10161 3 2 1 0 [2,8,9,1,7,6,0,5,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl258_ok : checkNarSlice certNarTbl 21485 sl258 = true := rfl

private def sl259 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20902 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2590 0 2 3 0 [1,2,6,7,9]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 4384 0 3 2 0 [3,0,2,8,9,4,5])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 506 0 3 0 0 [0,2,8])) (DG 8 0)) (DG 2 0)) (DR 4))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 3328 0 1 3 0 [1,0,2,4,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1)) (SB (SW 1091 0 2 0 0 [7,2,1,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 10139 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl259_ok : checkNarSlice certNarTbl 21486 sl259 = true := rfl

private def sl260 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (BP 3 (DN (SW 20922 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20934 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 5593 1 0 2 0 [8,4,3,2,1,9,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 4126 3 2 0 0 [4,8,9,7,6,3,2])) (DF 0) (DF 0) (SB (SW 721 3 0 0 0 [4,3,3,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 7712 3 1 0 0 [7,9,8,6,4,3,5,2,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (SB (SW 2343 3 2 1 0 [2,9,1,5,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl260_ok : checkNarSlice certNarTbl 21487 sl260 = true := rfl

private def sl261 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20903 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 13829 0 1 2 3 [0,1,2,3,4,5,7,8,9]))) (DG 2 0)) (BS 3 (DG 9 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 2864 3 0 2 0 [4,7,9,2,0,6])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 447 3 0 0 0 [4,7,0])) (DR 4)) (DG 2 0)) (DR 3))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 3328 0 1 3 0 [1,0,2,3,7,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (SB (SW 1090 0 2 0 0 [7,2,1,9,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 2343 3 2 1 0 [2,9,1,5,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20933 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 744 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (SB (SW 744 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2431 3 2 1 0 [2,9,1,6,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl261_ok : checkNarSlice certNarTbl 21488 sl261 = true := rfl

private def sl262 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 2590 0 2 3 0 [1,2,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1071 3 1 0 0 [7,9,6,5,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (SB (SW 3073 3 0 2 0 [5,8,9,3,0,4])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1071 3 1 0 0 [2,8,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (BP 3 (DN (SW 20934 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 744 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 744 0 3 0 0 [5,1,2,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (SB (SW 2431 3 2 1 0 [2,9,1,5,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl262_ok : checkNarSlice certNarTbl 21490 sl262 = true := rfl

private def sl263 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13829 0 1 2 3 [0,1,2,3,4,5,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 9 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 1) (SB (SW 744 0 3 0 0 [5,1,2,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (SB (SW 3074 3 2 0 0 [4,9,7,3,6,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 2431 3 2 1 0 [2,9,1,5,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20923 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 11098 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 7 0)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2505 0 1 3 0 [6,1,0,2,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (SB (SW 3196 0 2 3 0 [3,0,1,2,4,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 745 2 3 0 0 [1,6,7,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl263_ok : checkNarSlice certNarTbl 21492 sl263 = true := rfl

private def sl264 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20924 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 11160 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DG 7 0)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2569 0 1 3 0 [1,0,2,4,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10609 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20925 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 11130 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 6 0)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2569 0 1 3 0 [1,0,2,4,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10610 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl264_ok : checkNarSlice certNarTbl 21494 sl264 = true := rfl

private def sl265 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20926 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DN (SW 11107 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DG 7 0)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2510 0 3 2 0 [3,2,9,5,6])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 3140 1 0 3 0 [6,3,4,5,1,2])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (SB (SW 745 2 3 0 0 [1,5,7,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 20927 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 9 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 11105 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DR 9)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 745 0 3 0 0 [5,1,2,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (SB (SW 2473 3 0 2 0 [4,7,9,0,6])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4292 1 2 3 0 [0,3,4,1,5,2,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl265_ok : checkNarSlice certNarTbl 21496 sl265 = true := rfl

private def sl266 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20928 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 746 0 3 0 0 [6,1,2,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (SB (SW 746 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [3,3,0,1,4,4,6])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 723 1 3 0 0 [0,3,5,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl266_ok : checkNarSlice certNarTbl 21498 sl266 = true := rfl

private def sl267 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20929 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4376 0 2 3 0 [3,0,1,2,4,7,8])) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 214 0 3 0 0 [3,2])) (DG 2 1)) (DG 2 0)) (DR 4))) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 724 1 3 0 0 [6,4,5,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl267_ok : checkNarSlice certNarTbl 21499 sl267 = true := rfl

private def sl268 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 20930 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 746 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 214 0 3 0 0 [3,2])) (DG 2 1)) (DG 2 0)) (DR 4))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 8) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 3329 0 1 3 0 [1,0,2,3,4,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 6) (DF 1)) (DF 0) (SB (SW 5222 3 1 2 0 [2,7,8,0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl268_ok : checkNarSlice certNarTbl 21500 sl268 = true := rfl

private def sl269 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (BP 3 (DN (SW 20931 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 746 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (BS 3 (BP 3 (DN (SW 214 0 3 0 0 [3,2])) (DG 2 1)) (DG 2 0)) (DG 6 0))) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 746 0 3 0 0 [5,1,2,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 7) (DF 1)) (DF 0) (SB (SW 723 1 3 0 0 [0,3,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl269_ok : checkNarSlice certNarTbl 21501 sl269 = true := rfl

private def sl270 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20932 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 9 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 2900 3 0 2 0 [4,8,7,9,0,6])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 222 0 3 0 0 [0,2])) (DG 2 1)) (DG 2 0)) (DR 3))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 724 1 3 0 0 [6,3,4,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (DF 0) (SB (SW 2901 3 2 1 0 [2,7,9,1,5,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl270_ok : checkNarSlice certNarTbl 21502 sl270 = true := rfl

private def sl271 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20935 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 21023 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21023 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 22450 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0))))))))) (DF 1) (SB (SW 5634 3 1 0 0 [6,8,7,3,2,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 10635 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1)) (DF 0) (SB (SW 5634 1 3 2 0 [0,4,3,7,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10635 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0)) (SB (SW 8018 1 0 2 0 [8,4,2,3,7,0,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 8018 3 2 0 0 [4,8,9,7,3,6,2,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl271_ok : checkNarSlice certNarTbl 21503 sl271 = true := rfl

private def sl272 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20936 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 21024 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 21595 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 23005 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0))))))))) (DF 1) (SB (SW 6902 3 1 0 0 [6,9,8,7,4,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 5703 3 1 0 0 [6,9,8,4,3,2,5,1])) (DF 1)) (DF 0) (SB (SW 722 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8041 1 3 2 0 [0,2,4,3,8,7,9,1,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10648 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 10042 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,5])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl272_ok : checkNarSlice certNarTbl 21504 sl272 = true := rfl

private def sl273 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20940 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21028 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23492 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 23634 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 11899 3 1 2 0 [8,9,7,4,3,2,6])) (DG 6 1)))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10389 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DN (SW 472 1 2 0 0 [4,3,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 7898 1 2 0 0 [8,4,3,2,9,6,5,7,1])) (DN (SW 472 1 2 0 0 [4,3,6]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DN (SW 770 1 2 0 0 [8,3,9,6])))))))))) (DF 4)) (DF 1) (SB (SW 3313 3 1 0 0 [9,8,7,4,3,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 786 3 1 0 0 [9,8,4,3])) (DF 1)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,4,7])) (DF 0)) (SB (SW 8289 0 2 3 0 [2,0,1,3,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl273_ok : checkNarSlice certNarTbl 21505 sl273 = true := rfl

private def sl274 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20938 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21026 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22688 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])))) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22757 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1)))))))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 8710 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10651 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl274_ok : checkNarSlice certNarTbl 21506 sl274 = true := rfl

private def sl275 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 20939 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 21027 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23182 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 23616 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1)))))))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [2,4,8,7])) (DF 0)) (DF 4) (SB (SW 10648 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,5])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl275_ok : checkNarSlice certNarTbl 21507 sl275 = true := rfl

private def sl276 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20941 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 13831 0 1 2 3 [0,1,2,3,4,6,7,8,9]))) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 0) (DG 4 0))))))))) (DF 1) (SB (SW 2862 3 0 1 0 [6,7,5,1,0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (DF 0) (SB (SW 4383 2 3 1 0 [1,5,6,7,8,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 1090 2 0 0 0 [9,6,5,7,1])) (DF 4) (DF 4) (DF 6) (DF 6) (DF 4) (DF 4) (DF 4)) (SB (SW 2860 3 0 2 0 [4,7,9,2,0,3])) (DF 0) (DF 0) (SB (SW 721 3 2 0 0 [4,3,3,6])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13831 0 1 2 3 [0,1,2,3,4,6,7,8,9])) (DG 4 1)) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 0) (DG 4 0))))))))) (DF 1) (SB (SW 4186 3 0 1 0 [6,7,5,1,0,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (DF 0) (SB (SW 744 2 3 0 0 [1,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 3073 3 0 2 0 [4,7,9,2,0,3])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl276_ok : checkNarSlice certNarTbl 21508 sl276 = true := rfl

private def sl277 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 20942 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 0) (DG 4 0))))))))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 11097 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 6 0)))) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 4308 3 0 1 0 [6,7,5,1,0,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (DF 0) (SB (SW 745 2 3 0 0 [1,5,6,9])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 2510 2 3 0 0 [3,6,7,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 20943 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 0) (DG 4 0))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 4371 0 1 3 0 [5,1,0,3,4,7,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (DF 0) (SB (SW 724 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 2902 3 0 2 0 [4,8,7,0,3,6])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,5])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl277_ok : checkNarSlice certNarTbl 21510 sl277 = true := rfl

private def sl278 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21020 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23634 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 11899 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 472 1 2 0 0 [5,4,7])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 770 1 2 0 0 [8,4,9,7])) (DG 1 1))))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 472 1 3 0 0 [4,5,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 774 0 1 0 0 [6,1,0,3])) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 1)) (SB (SW 5784 0 2 3 0 [3,0,1,2,4,6,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,4,6])) (DF 0))
]
private theorem sl278_ok : checkNarSlice certNarTbl 21512 sl278 = true := rfl

private def sl279 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21021 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18508 1 0 2 3 [3,4,0,1,2,5,6,8,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12317 0 1 2 3 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DL 6) (BP 3 (DN (SW 712 1 3 0 0 [5,6,8,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 2526 1 0 3 0 [5,3,1,2,6])) (DG 2 1))))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 712 1 2 0 0 [8,9,5,6])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 712 1 0 0 0 [8,7,0,2])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 774 0 1 0 0 [7,2,0,3])) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 2)) (SB (SW 10786 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 2 0 0 [0,0,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 704 3 2 0 0 [2,7,9,6])) (DF 0))
]
private theorem sl279_ok : checkNarSlice certNarTbl 21513 sl279 = true := rfl

private def sl280 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21022 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18508 1 2 3 0 [3,4,6,7,5,9,8,0,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12317 2 1 3 0 [6,7,5,3,4,9,1,0])) (DG 2 1))) (DG 1 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,7])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,7])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 2526 1 2 0 0 [9,3,7,5,8])) (DG 1 1))))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 5539 1 3 0 0 [6,3,4,7,8,5,0,1])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 712 1 0 0 0 [6,5,0,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 2528 1 0 3 0 [6,5,0,1,7])) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 1)) (SB (SW 1120 2 3 0 0 [3,6,7,4,9])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1120 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,5])) (DF 0))
]
private theorem sl280_ok : checkNarSlice certNarTbl 21514 sl280 = true := rfl

private def sl281 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20954 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16433 3 1 2 0 [8,9,5,4,3,6,2,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3131 1 2 3 0 [0,3,4,5,2,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [1,6,7])) (DF 0))
]
private theorem sl281_ok : checkNarSlice certNarTbl 21515 sl281 = true := rfl

private def sl282 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20953 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23575 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10787 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8045 1 2 3 0 [0,3,4,5,1,7,2,9,8])) (DF 0))
]
private theorem sl282_ok : checkNarSlice certNarTbl 21516 sl282 = true := rfl

private def sl283 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20956 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12304 3 1 0 2 [8,7,9,3,2,0,1,6])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DL 6) (BP 3 (DG 2 1) (DN (SW 711 1 3 0 0 [5,6,8,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 472 1 0 0 0 [4,3,1]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))))))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8046 1 2 3 0 [0,3,4,1,6,2,8,9,7])) (DF 0))
]
private theorem sl283_ok : checkNarSlice certNarTbl 21517 sl283 = true := rfl

private def sl284 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20955 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16440 3 1 2 0 [8,9,4,3,6,5,2,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 711 1 3 0 0 [6,7,8,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 712 1 0 0 0 [6,5,0,1]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2458 1 2 3 0 [0,3,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [1,5,7])) (DF 0))
]
private theorem sl284_ok : checkNarSlice certNarTbl 21518 sl284 = true := rfl

private def sl285 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20958 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16440 3 1 0 2 [9,8,4,3,0,1,7,6,5])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 10395 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 712 1 0 0 0 [6,5,0,1]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [1,5,7])) (DF 0))
]
private theorem sl285_ok : checkNarSlice certNarTbl 21519 sl285 = true := rfl

private def sl286 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20957 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22758 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1983 2 1 3 0 [5,6,8])) (DF 0))
]
private theorem sl286_ok : checkNarSlice certNarTbl 21520 sl286 = true := rfl

private def sl287 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21003 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23617 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 5859 3 1 0 0 [7,8,4,3,6,2,0,1])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))))))) (DF 1)) (DF 2) (SB (SW 373 1 2 0 0 [8,4,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4282 1 2 3 0 [0,3,4,5,1,7,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,4,6])) (DF 0))
]
private theorem sl287_ok : checkNarSlice certNarTbl 21521 sl287 = true := rfl

private def sl288 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 21002 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23618 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 7897 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))))))) (DF 1)) (DF 2) (SB (SW 786 2 1 0 0 [7,6,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 10788 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 707 2 3 0 0 [1,7,2,8])) (DF 0))
]
private theorem sl288_ok : checkNarSlice certNarTbl 21522 sl288 = true := rfl

private def sl289 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21005 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18507 1 0 2 3 [3,4,0,1,2,6,8,7,9])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DL 6) (BP 3 (DN (SW 7901 1 0 3 0 [5,4,3,0,1,2,6,8,7])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))))))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 373 1 2 0 0 [8,4,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 707 2 3 0 0 [1,6,2,7])) (DF 0))
]
private theorem sl289_ok : checkNarSlice certNarTbl 21523 sl289 = true := rfl

private def sl290 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21004 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18456 1 3 0 2 [4,3,8,9,0,2,1,6,5])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 7911 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 712 1 0 0 0 [6,5,0,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))))))) (DF 1)) (DF 2) (SB (SW 718 2 1 0 0 [9,7,6,8])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 4284 1 3 2 0 [0,3,4,9,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 718 2 1 0 0 [1,5,6,0])) (DF 0))
]
private theorem sl290_ok : checkNarSlice certNarTbl 21524 sl290 = true := rfl

private def sl291 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21007 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18456 1 3 2 0 [4,3,9,8,6,7,5,0,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 1375 1 3 0 0 [6,6,3,4,7,9])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 0 0 0 [7,8,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))))))) (DF 1)) (DF 2) (SB (SW 373 1 2 0 0 [9,3,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [5,7,8])) (DF 0))
]
private theorem sl291_ok : checkNarSlice certNarTbl 21525 sl291 = true := rfl

private def sl292 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21006 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18450 1 3 2 0 [4,3,8,9,7,5,0,2,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 7903 1 3 0 0 [6,3,4,8,9,7,5,0,1])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 712 1 0 0 0 [6,5,0,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10658 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,5])) (DF 0))
]
private theorem sl292_ok : checkNarSlice certNarTbl 21526 sl292 = true := rfl

private def sl293 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21025 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23451 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 16168 1 3 2 0 [4,3,2,8,9,6,5,0,1])) (DG 6 1)) (DG 4 0)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 4342 3 1 0 0 [6,9,8,3,2,5,1])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 4 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 774 0 1 0 0 [5,1,0,2])) (DR 6)) (DG 4 0)))))))) (DF 1)) (DF 0) (SB (SW 3121 1 3 2 0 [0,2,4,3,7,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 471 3 2 0 0 [7,9,5])) (DF 0)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 7808 3 2 0 0 [4,8,9,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl293_ok : checkNarSlice certNarTbl 21527 sl293 = true := rfl

private def sl294 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21023 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22450 1 3 0 2 [4,2,3,8,7,9,0,1,6,5]))) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 4166 3 1 0 0 [6,9,8,7,3,5,1]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 472 1 0 0 0 [3,2,1]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)))))))) (DF 1)) (DF 0) (SB (SW 3137 1 3 2 0 [0,4,3,7,9,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,5])) (DF 0)) (SB (SW 8019 1 0 2 0 [8,4,2,3,7,0,1,9,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 954 3 2 0 0 [4,4,8,9,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl294_ok : checkNarSlice certNarTbl 21528 sl294 = true := rfl

private def sl295 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21024 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23005 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 4300 3 1 0 0 [6,8,3,2,5,0,1])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 4 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)))))))) (DF 1)) (DF 0) (SB (SW 722 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 373 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 924 3 2 0 0 [4,8,9,3,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl295_ok : checkNarSlice certNarTbl 21529 sl295 = true := rfl

private def sl296 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21028 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23634 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 11899 3 1 2 0 [8,9,7,4,3,2,6])) (DG 6 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 472 1 3 0 0 [3,4,9])) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 4 1)))) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 774 0 1 0 0 [5,1,0,2])) (DR 6))))))))) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,6])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,6])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 770 1 2 0 0 [8,3,9,6])) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 4)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,5])) (DF 0)) (SB (SW 4472 3 0 2 0 [4,8,7,9,0,3,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl296_ok : checkNarSlice certNarTbl 21530 sl296 = true := rfl

private def sl297 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21026 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22757 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 471 1 3 0 0 [3,4,9]))))) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))))))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [1,5,6])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl297_ok : checkNarSlice certNarTbl 21531 sl297 = true := rfl

private def sl298 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21027 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23616 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 8097 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DG 4 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 4 1)))) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DG 4 1))))))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [5,6,7])) (DF 0)) (DF 4) (SB (SW 373 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl298_ok : checkNarSlice certNarTbl 21532 sl298 = true := rfl

private def sl299 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21031 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23457 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22431 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 6 1)) (DG 3 0)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 5542 1 3 0 0 [5,3,2,6,8,9,4,1])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 712 1 0 0 0 [5,4,0,1])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 774 0 1 0 0 [4,1,0,2])) (DR 6)) (DG 3 0)))))))) (DF 1)) (SB (SW 10347 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3107 2 1 3 0 [1,5,0,2,3,9])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 471 3 2 0 0 [7,9,4])) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl299_ok : checkNarSlice certNarTbl 21533 sl299 = true := rfl

private def sl300 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21029 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22451 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 10382 3 1 0 0 [6,9,8,7,5,3,2,4,0,1]))) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 472 3 0 0 0 [9,7,1]))) (DG 3 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)))))))) (DF 1)) (SB (SW 954 3 2 0 0 [3,3,8,9,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3145 1 2 3 0 [0,1,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 718 2 1 0 0 [1,4,5,0])) (DF 0)) (SB (SW 8021 1 0 2 0 [8,3,2,7,0,1,9,5,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl300_ok : checkNarSlice certNarTbl 21534 sl300 = true := rfl

private def sl301 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21030 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17112 1 3 0 2 [3,2,8,7,9,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10405 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 712 1 0 0 0 [5,4,0,1])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)))))))) (DF 1)) (SB (SW 6906 3 0 2 0 [3,8,7,9,2,0,1,6,5])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 718 2 1 0 0 [1,4,5,0])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 718 2 1 0 0 [9,6,5,8])) (DF 3) (DF 3) (DF 3))
]
private theorem sl301_ok : checkNarSlice certNarTbl 21535 sl301 = true := rfl

private def sl302 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21034 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 18508 1 3 0 2 [3,2,8,7,9,0,1,5,6])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 12317 3 1 0 2 [8,7,9,3,2,0,6,5])) (DG 6 1))) (DG 1 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DN (SW 712 1 2 0 0 [8,9,5,6])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 712 1 2 0 0 [8,9,5,6])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 2528 1 2 0 0 [8,9,5,6,7])) (DG 1 1))))))))) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 712 1 3 0 0 [5,6,8,9])) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 712 1 0 0 0 [5,4,0,1])) (DG 3 1)))) (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 774 0 1 0 0 [4,1,0,2])) (DR 6)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3))) (DF 1)) (SB (SW 8301 0 2 3 0 [2,0,1,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,2,3,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,3,7])) (DF 0))
]
private theorem sl302_ok : checkNarSlice certNarTbl 21536 sl302 = true := rfl

private def sl303 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21032 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22758 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 711 1 3 0 0 [5,6,8,9]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 473 3 0 0 0 [9,7,1]))))) (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))))))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [1,4,6])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl303_ok : checkNarSlice certNarTbl 21537 sl303 = true := rfl

private def sl304 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21033 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 18450 1 3 0 2 [3,2,8,7,9,1,5,6,4])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 7912 1 0 3 0 [5,2,3,4,1,6,8,7,9])) (DG 3 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 356 3 0 0 0 [6,7,1])) (DG 3 1)))) (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DG 3 1))))))))) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [4,6,7])) (DF 0)) (DF 3) (SB (SW 718 2 1 0 0 [9,6,5,8])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 20944 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22737 3 1 2 0 [8,9,5,4,3,7,6,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8048 1 3 2 0 [0,3,5,2,8,9,1,7,6])) (DF 0))
]
private theorem sl304_ok : checkNarSlice certNarTbl 21538 sl304 = true := rfl

private def sl305 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 20945 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22714 3 1 2 0 [8,9,7,4,3,6,5,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 8048 1 2 3 0 [0,3,4,1,5,6,2,9,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 20946 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16392 2 1 3 0 [6,7,5,3,4,8,1,0,2]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 2 3 0 0 [1,5,7,2,8])) (DF 0))
]
private theorem sl305_ok : checkNarSlice certNarTbl 21540 sl305 = true := rfl

private def sl306 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20947 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23574 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (SB (SW 10652 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10659 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 20948 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22752 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (SB (SW 10932 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [1,7,8])) (DF 0))
]
private theorem sl306_ok : checkNarSlice certNarTbl 21542 sl306 = true := rfl

private def sl307 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 20949 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22756 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 8080 1 0 2 0 [8,3,4,7,2,1,9,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [1,6,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20950 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22748 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))))) (DF 2) (SB (SW 10657 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5638 1 3 2 0 [0,3,4,2,8,9,6,5])) (DF 0))
]
private theorem sl307_ok : checkNarSlice certNarTbl 21544 sl307 = true := rfl

private def sl308 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20951 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22745 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (SB (SW 10660 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [1,7,8])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20952 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22764 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 8047 1 2 0 0 [8,4,3,9,6,5,7,1,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 3 0 0 [0,4,2,7])) (DF 0))
]
private theorem sl308_ok : checkNarSlice certNarTbl 21546 sl308 = true := rfl

private def sl309 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20959 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20977 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (SB (SW 4523 2 0 1 0 [9,7,6,2,8,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5464 3 2 0 0 [5,8,9,4,7,3,2,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20960 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2596 0 2 3 0 [1,2,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (SB (SW 7695 0 2 1 0 [8,2,1,9,7,6,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10158 3 2 1 0 [2,8,9,1,7,6,0,5,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl309_ok : checkNarSlice certNarTbl 21548 sl309 = true := rfl

private def sl310 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20961 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 2596 0 2 3 0 [1,2,6,7,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 4683 1 0 2 0 [8,3,4,7,0,2,1,9])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 10138 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20962 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20978 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))))) (SB (SW 5594 1 0 2 0 [8,4,3,2,1,9,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl310_ok : checkNarSlice certNarTbl 21550 sl310 = true := rfl

private def sl311 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20963 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20979 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (SB (SW 4365 0 1 2 0 [8,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20964 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 13860 0 1 2 3 [0,1,2,3,4,5,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1337 1 2 0 0 [8,8,4,3,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl311_ok : checkNarSlice certNarTbl 21552 sl311 = true := rfl

private def sl312 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20977 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 744 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 2596 0 2 3 0 [1,2,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1071 3 1 0 0 [2,8,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 2596 0 2 3 0 [1,2,6,7,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 3070 3 1 2 0 [2,7,8,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl312_ok : checkNarSlice certNarTbl 21554 sl312 = true := rfl

private def sl313 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20978 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20979 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13860 0 1 2 3 [0,1,2,3,4,5,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl313_ok : checkNarSlice certNarTbl 21557 sl313 = true := rfl

private def sl314 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20965 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 11025 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2506 0 2 3 0 [3,0,1,2,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20966 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 11012 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10611 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl314_ok : checkNarSlice certNarTbl 21560 sl314 = true := rfl

private def sl315 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20967 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 11009 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10612 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20968 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (DN (SW 10998 2 1 0 0 [9,7,6,5,8,4,3,1,0,2]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl315_ok : checkNarSlice certNarTbl 21562 sl315 = true := rfl

private def sl316 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20969 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 11109 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 20970 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 11057 2 1 0 0 [9,6,5,8,3,4,7,1,0,2]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl316_ok : checkNarSlice certNarTbl 21564 sl316 = true := rfl

private def sl317 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20971 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 746 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20972 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl317_ok : checkNarSlice certNarTbl 21566 sl317 = true := rfl

private def sl318 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20973 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3132 1 2 3 0 [0,3,4,6,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20974 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20975 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl318_ok : checkNarSlice certNarTbl 21568 sl318 = true := rfl

private def sl319 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20976 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20982 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23434 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3158 1 3 2 0 [0,4,7,9,1,6])) (DF 0)) (DF 4) (DF 4) (SB (SW 740 0 2 0 0 [7,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 10349 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl319_ok : checkNarSlice certNarTbl 21571 sl319 = true := rfl

private def sl320 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20980 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22403 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5636 1 3 2 0 [0,2,4,3,7,1,6,5])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 5622 3 0 2 0 [4,8,7,9,2,0,3,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20981 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22988 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5637 1 3 2 0 [0,2,4,3,8,7,9,6])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10650 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (SB (SW 6908 3 0 2 0 [4,8,7,9,2,0,1,3,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl320_ok : checkNarSlice certNarTbl 21573 sl320 = true := rfl

private def sl321 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20985 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23575 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 471 1 2 0 0 [4,3,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 471 1 2 0 0 [4,3,6]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))))))))) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,4,7])) (DF 0)) (SB (SW 5941 3 0 2 0 [4,8,7,9,0,1,3,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 20983 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22712 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6260 1 3 2 0 [2,4,3,8,7,9,6,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl321_ok : checkNarSlice certNarTbl 21575 sl321 = true := rfl

private def sl322 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 20984 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 23573 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [1,6,7])) (DF 0)) (DF 4) (SB (SW 10650 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20986 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 12094 0 1 2 3 [0,1,2,3,4,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 740 0 2 0 0 [7,9,5,6])) (DF 4) (DF 4) (DF 6) (DF 6) (DF 4) (DF 4) (DF 4)) (SB (SW 2863 3 0 2 0 [4,7,2,0,1,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl322_ok : checkNarSlice certNarTbl 21577 sl322 = true := rfl

private def sl323 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 12094 0 1 2 3 [0,1,2,3,4,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 3075 3 0 2 0 [4,7,2,0,1,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 20987 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 11022 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))))) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 2180 3 0 2 0 [4,7,0,3])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl323_ok : checkNarSlice certNarTbl 21579 sl323 = true := rfl

private def sl324 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20988 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 3936 3 0 2 0 [4,8,7,0,1,3,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20991 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22678 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3158 1 3 2 0 [0,3,7,9,1,6])) (DF 0)) (DF 3) (DF 3) (SB (SW 740 0 2 0 0 [7,9,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl324_ok : checkNarSlice certNarTbl 21581 sl324 = true := rfl

private def sl325 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20989 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22405 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10642 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20990 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 22634 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4301 1 3 2 0 [0,3,8,7,9,5,6])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 10655 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl325_ok : checkNarSlice certNarTbl 21583 sl325 = true := rfl

private def sl326 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 20994 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 12304 2 1 3 0 [5,6,4,3,9,8,7,1])) (DG 3 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (DN (SW 711 1 2 0 0 [8,9,5,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 711 1 2 0 0 [8,9,5,6]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))))))))) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1983 3 1 2 0 [7,8,5])) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 20992 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22713 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 10661 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl326_ok : checkNarSlice certNarTbl 21585 sl326 = true := rfl

private def sl327 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 20993 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DN (SW 22747 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [1,6,7])) (DF 0)) (DF 3) (SB (SW 10655 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20995 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 20998 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (SB (SW 740 0 2 0 0 [7,9,4,6])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl327_ok : checkNarSlice certNarTbl 21587 sl327 = true := rfl

private def sl328 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20998 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 20996 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (DN (SW 10997 2 1 0 0 [9,6,5,4,8,3,2,7,1,0]))))) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 20997 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl328_ok : checkNarSlice certNarTbl 21589 sl328 = true := rfl

private def sl329 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 20999 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23614 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 773 3 2 0 0 [5,8,9,4])) (DG 2 1))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 730 1 2 0 0 [8,4,9,7])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [4,5,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 2 0 0 [0,4,1,6])) (DF 0))
]
private theorem sl329_ok : checkNarSlice certNarTbl 21592 sl329 = true := rfl

private def sl330 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 21000 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23622 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 5731 0 3 2 0 [3,0,2,1,7,8,9,5])) (DG 2 1))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 5646 1 0 3 0 [5,3,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 730 1 2 0 0 [8,4,9,6])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4309 1 2 3 0 [0,4,1,6,2,8,7])) (DF 0))
]
private theorem sl330_ok : checkNarSlice certNarTbl 21593 sl330 = true := rfl

private def sl331 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21001 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18437 1 2 3 0 [3,4,6,7,5,8,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 6) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 773 2 3 0 0 [3,6,7,4])) (DG 2 1))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 792 1 2 0 0 [4,3,6,7])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10664 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 2 0 0 [0,3,1,5])) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21010 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23438 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 1) (SB (SW 10384 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 472 3 2 0 0 [7,9,5])) (DF 0)) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 7806 3 0 2 0 [4,8,7,9,2,0,1,3,5])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl331_ok : checkNarSlice certNarTbl 21594 sl331 = true := rfl

private def sl332 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21008 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22441 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 1) (SB (SW 10635 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 3 2 0 0 [7,9,6,5])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 5623 3 0 2 0 [4,8,7,9,2,0,6,5])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 21009 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22992 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (SB (SW 10043 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 1337 3 2 0 0 [4,4,8,9,3,6])) (DR 4)) (DL 4)) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 5703 3 1 0 0 [6,9,8,4,3,2,5,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 2 0 0 [0,3,1,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 730 1 2 0 0 [8,3,9,6])) (DF 4) (DF 4) (DF 4))
]
private theorem sl332_ok : checkNarSlice certNarTbl 21596 sl332 = true := rfl

private def sl333 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21013 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23618 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 7895 1 0 2 0 [8,4,2,3,7,0,1,9,5])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 5536 1 2 0 0 [8,4,3,2,9,5,7,1])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))))))))) (DF 4)) (DF 1) (SB (SW 786 3 1 0 0 [9,8,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 3 2 0 0 [7,9,5])) (DF 0)) (SB (SW 10789 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21011 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22743 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 1) (SB (SW 8710 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 730 1 2 0 0 [0,3,1,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl333_ok : checkNarSlice certNarTbl 21598 sl333 = true := rfl

private def sl334 : List NarTree := [
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 21012 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 18430 1 3 2 0 [4,3,2,8,9,7,6,0,1])) (DG 4 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 8) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 740 0 3 0 0 [2,4,7,8])) (DR 4))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [2,4,8,7])) (DF 0)) (DF 4) (SB (SW 730 1 2 0 0 [8,3,9,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21016 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23456 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 472 3 2 0 0 [7,9,4])) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (SB (SW 992 3 1 0 0 [6,9,5,5,3])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl334_ok : checkNarSlice certNarTbl 21600 sl334 = true := rfl

private def sl335 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21014 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22443 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 3 2 0 0 [7,9,6,4])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (SB (SW 10632 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 21015 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23009 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 4365 0 3 2 0 [2,3,8,9,4,6,5])) (DR 3)) (DL 3)) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4302 1 3 2 0 [0,3,7,9,1,5,4])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 4303 1 0 2 0 [8,2,7,1,9,5,6])) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl335_ok : checkNarSlice certNarTbl 21602 sl335 = true := rfl

private def sl336 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21019 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 18507 1 3 0 2 [3,2,8,7,9,1,5,6,4])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DN (SW 7899 1 0 2 0 [8,3,2,7,0,1,9,5,4])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 4177 1 0 2 0 [8,3,2,7,1,9,5])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))))))))) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 3 2 0 0 [7,9,4])) (DF 0)) (DF 1) (SB (SW 373 1 3 0 0 [5,3,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21017 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22746 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1129 2 3 0 0 [1,4,6,9,7])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 8081 1 0 3 0 [5,2,3,4,1,6,8,7,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl336_ok : checkNarSlice certNarTbl 21604 sl336 = true := rfl

private def sl337 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 21018 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 18449 1 3 0 2 [3,2,8,7,9,0,1,5,6])) (DG 3 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 1 1)) (BP 2 (BS 3 (DL 3) (BP 3 (DN (SW 740 0 3 0 0 [2,3,7,8])) (DR 3))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [2,3,8,7])) (DF 0)) (DF 3) (SB (SW 4303 1 0 2 0 [8,2,7,1,9,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 730 1 3 0 0 [5,3,6,9])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21035 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2348 2 0 3 0 [4,3,0,2,9])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10180 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl337_ok : checkNarSlice certNarTbl 21606 sl337 = true := rfl

theorem nar_part50_ok : ∀ i, 21145 ≤ i → i < 21608 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 21368
  · 
    by_cases h1 : i < 21245
    · 
      by_cases h2 : i < 21193
      · 
        by_cases h3 : i < 21168
        · 
          by_cases h4 : i < 21156
          · 
            by_cases h5 : i < 21151
            · 
              by_cases h6 : i < 21147
              · 
                by_cases h7 : i < 21146
                · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 21146; omega)
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 21147; omega)
              · 
                by_cases h8 : i < 21148
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 21148; omega)
                · 
                  by_cases h9 : i < 21149
                  · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 21149; omega)
                  · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 21151; omega)
            · 
              by_cases h10 : i < 21153
              · 
                by_cases h11 : i < 21152
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 21152; omega)
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 21153; omega)
              · 
                by_cases h12 : i < 21154
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 21154; omega)
                · 
                  by_cases h13 : i < 21155
                  · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 21155; omega)
                  · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 21156; omega)
          · 
            by_cases h14 : i < 21161
            · 
              by_cases h15 : i < 21158
              · 
                by_cases h16 : i < 21157
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 21157; omega)
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 21158; omega)
              · 
                by_cases h17 : i < 21159
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 21159; omega)
                · 
                  by_cases h18 : i < 21160
                  · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 21160; omega)
                  · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 21161; omega)
            · 
              by_cases h19 : i < 21165
              · 
                by_cases h20 : i < 21162
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 21162; omega)
                · 
                  by_cases h21 : i < 21163
                  · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 21163; omega)
                  · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 21165; omega)
              · 
                by_cases h22 : i < 21166
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 21166; omega)
                · 
                  by_cases h23 : i < 21167
                  · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 21167; omega)
                  · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 21168; omega)
        · 
          by_cases h24 : i < 21178
          · 
            by_cases h25 : i < 21173
            · 
              by_cases h26 : i < 21170
              · 
                by_cases h27 : i < 21169
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 21169; omega)
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 21170; omega)
              · 
                by_cases h28 : i < 21171
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 21171; omega)
                · 
                  by_cases h29 : i < 21172
                  · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 21172; omega)
                  · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 21173; omega)
            · 
              by_cases h30 : i < 21175
              · 
                by_cases h31 : i < 21174
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 21174; omega)
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 21175; omega)
              · 
                by_cases h32 : i < 21176
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 21176; omega)
                · 
                  by_cases h33 : i < 21177
                  · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 21177; omega)
                  · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 21178; omega)
          · 
            by_cases h34 : i < 21184
            · 
              by_cases h35 : i < 21180
              · 
                by_cases h36 : i < 21179
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 21179; omega)
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 21180; omega)
              · 
                by_cases h37 : i < 21181
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 21181; omega)
                · 
                  by_cases h38 : i < 21182
                  · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 21182; omega)
                  · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 21184; omega)
            · 
              by_cases h39 : i < 21189
              · 
                by_cases h40 : i < 21186
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 21186; omega)
                · 
                  by_cases h41 : i < 21188
                  · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 21188; omega)
                  · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 21189; omega)
              · 
                by_cases h42 : i < 21190
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 21190; omega)
                · 
                  by_cases h43 : i < 21191
                  · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 21191; omega)
                  · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 21193; omega)
      · 
        by_cases h44 : i < 21217
        · 
          by_cases h45 : i < 21204
          · 
            by_cases h46 : i < 21199
            · 
              by_cases h47 : i < 21195
              · 
                by_cases h48 : i < 21194
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 21194; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 21195; omega)
              · 
                by_cases h49 : i < 21196
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 21196; omega)
                · 
                  by_cases h50 : i < 21197
                  · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 21197; omega)
                  · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 21199; omega)
            · 
              by_cases h51 : i < 21201
              · 
                by_cases h52 : i < 21200
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 21200; omega)
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 21201; omega)
              · 
                by_cases h53 : i < 21202
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 21202; omega)
                · 
                  by_cases h54 : i < 21203
                  · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 21203; omega)
                  · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 21204; omega)
          · 
            by_cases h55 : i < 21211
            · 
              by_cases h56 : i < 21207
              · 
                by_cases h57 : i < 21206
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 21206; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 21207; omega)
              · 
                by_cases h58 : i < 21209
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 21209; omega)
                · 
                  by_cases h59 : i < 21210
                  · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 21210; omega)
                  · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 21211; omega)
            · 
              by_cases h60 : i < 21214
              · 
                by_cases h61 : i < 21212
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 21212; omega)
                · 
                  by_cases h62 : i < 21213
                  · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 21213; omega)
                  · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 21214; omega)
              · 
                by_cases h63 : i < 21215
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 21215; omega)
                · 
                  by_cases h64 : i < 21216
                  · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 21216; omega)
                  · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 21217; omega)
        · 
          by_cases h65 : i < 21230
          · 
            by_cases h66 : i < 21223
            · 
              by_cases h67 : i < 21219
              · 
                by_cases h68 : i < 21218
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 21218; omega)
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 21219; omega)
              · 
                by_cases h69 : i < 21220
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 21220; omega)
                · 
                  by_cases h70 : i < 21221
                  · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 21221; omega)
                  · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 21223; omega)
            · 
              by_cases h71 : i < 21227
              · 
                by_cases h72 : i < 21225
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 21225; omega)
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 21227; omega)
              · 
                by_cases h73 : i < 21228
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 21228; omega)
                · 
                  by_cases h74 : i < 21229
                  · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 21229; omega)
                  · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 21230; omega)
          · 
            by_cases h75 : i < 21236
            · 
              by_cases h76 : i < 21232
              · 
                by_cases h77 : i < 21231
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 21231; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 21232; omega)
              · 
                by_cases h78 : i < 21234
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 21234; omega)
                · 
                  by_cases h79 : i < 21235
                  · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 21235; omega)
                  · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 21236; omega)
            · 
              by_cases h80 : i < 21241
              · 
                by_cases h81 : i < 21238
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 21238; omega)
                · 
                  by_cases h82 : i < 21240
                  · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 21240; omega)
                  · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 21241; omega)
              · 
                by_cases h83 : i < 21242
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 21242; omega)
                · 
                  by_cases h84 : i < 21244
                  · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 21244; omega)
                  · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 21245; omega)
    · 
      by_cases h85 : i < 21292
      · 
        by_cases h86 : i < 21268
        · 
          by_cases h87 : i < 21257
          · 
            by_cases h88 : i < 21250
            · 
              by_cases h89 : i < 21247
              · 
                by_cases h90 : i < 21246
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 21246; omega)
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 21247; omega)
              · 
                by_cases h91 : i < 21248
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 21248; omega)
                · 
                  by_cases h92 : i < 21249
                  · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 21249; omega)
                  · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 21250; omega)
            · 
              by_cases h93 : i < 21252
              · 
                by_cases h94 : i < 21251
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 21251; omega)
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 21252; omega)
              · 
                by_cases h95 : i < 21254
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 21254; omega)
                · 
                  by_cases h96 : i < 21256
                  · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 21256; omega)
                  · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 21257; omega)
          · 
            by_cases h97 : i < 21262
            · 
              by_cases h98 : i < 21259
              · 
                by_cases h99 : i < 21258
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 21258; omega)
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 21259; omega)
              · 
                by_cases h100 : i < 21260
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 21260; omega)
                · 
                  by_cases h101 : i < 21261
                  · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 21261; omega)
                  · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 21262; omega)
            · 
              by_cases h102 : i < 21265
              · 
                by_cases h103 : i < 21263
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 21263; omega)
                · 
                  by_cases h104 : i < 21264
                  · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 21264; omega)
                  · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 21265; omega)
              · 
                by_cases h105 : i < 21266
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 21266; omega)
                · 
                  by_cases h106 : i < 21267
                  · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 21267; omega)
                  · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 21268; omega)
        · 
          by_cases h107 : i < 21278
          · 
            by_cases h108 : i < 21273
            · 
              by_cases h109 : i < 21270
              · 
                by_cases h110 : i < 21269
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 21269; omega)
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 21270; omega)
              · 
                by_cases h111 : i < 21271
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 21271; omega)
                · 
                  by_cases h112 : i < 21272
                  · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 21272; omega)
                  · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 21273; omega)
            · 
              by_cases h113 : i < 21275
              · 
                by_cases h114 : i < 21274
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 21274; omega)
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 21275; omega)
              · 
                by_cases h115 : i < 21276
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 21276; omega)
                · 
                  by_cases h116 : i < 21277
                  · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 21277; omega)
                  · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 21278; omega)
          · 
            by_cases h117 : i < 21283
            · 
              by_cases h118 : i < 21280
              · 
                by_cases h119 : i < 21279
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 21279; omega)
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 21280; omega)
              · 
                by_cases h120 : i < 21281
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 21281; omega)
                · 
                  by_cases h121 : i < 21282
                  · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 21282; omega)
                  · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 21283; omega)
            · 
              by_cases h122 : i < 21286
              · 
                by_cases h123 : i < 21284
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 21284; omega)
                · 
                  by_cases h124 : i < 21285
                  · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 21285; omega)
                  · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 21286; omega)
              · 
                by_cases h125 : i < 21288
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 21288; omega)
                · 
                  by_cases h126 : i < 21290
                  · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 21290; omega)
                  · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 21292; omega)
      · 
        by_cases h127 : i < 21338
        · 
          by_cases h128 : i < 21314
          · 
            by_cases h129 : i < 21302
            · 
              by_cases h130 : i < 21296
              · 
                by_cases h131 : i < 21294
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 21294; omega)
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 21296; omega)
              · 
                by_cases h132 : i < 21298
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 21298; omega)
                · 
                  by_cases h133 : i < 21300
                  · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 21300; omega)
                  · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 21302; omega)
            · 
              by_cases h134 : i < 21308
              · 
                by_cases h135 : i < 21305
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 21305; omega)
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 21308; omega)
              · 
                by_cases h136 : i < 21310
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 21310; omega)
                · 
                  by_cases h137 : i < 21312
                  · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 21312; omega)
                  · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 21314; omega)
          · 
            by_cases h138 : i < 21325
            · 
              by_cases h139 : i < 21319
              · 
                by_cases h140 : i < 21316
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 21316; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 21319; omega)
              · 
                by_cases h141 : i < 21321
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 21321; omega)
                · 
                  by_cases h142 : i < 21323
                  · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 21323; omega)
                  · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 21325; omega)
            · 
              by_cases h143 : i < 21331
              · 
                by_cases h144 : i < 21327
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 21327; omega)
                · 
                  by_cases h145 : i < 21329
                  · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 21329; omega)
                  · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 21331; omega)
              · 
                by_cases h146 : i < 21333
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 21333; omega)
                · 
                  by_cases h147 : i < 21335
                  · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 21335; omega)
                  · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 21338; omega)
        · 
          by_cases h148 : i < 21356
          · 
            by_cases h149 : i < 21346
            · 
              by_cases h150 : i < 21341
              · 
                by_cases h151 : i < 21340
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 21340; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 21341; omega)
              · 
                by_cases h152 : i < 21342
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 21342; omega)
                · 
                  by_cases h153 : i < 21344
                  · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 21344; omega)
                  · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 21346; omega)
            · 
              by_cases h154 : i < 21352
              · 
                by_cases h155 : i < 21348
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 21348; omega)
                · 
                  by_cases h156 : i < 21350
                  · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 21350; omega)
                  · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 21352; omega)
              · 
                by_cases h157 : i < 21354
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 21354; omega)
                · 
                  by_cases h158 : i < 21355
                  · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 21355; omega)
                  · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 21356; omega)
          · 
            by_cases h159 : i < 21361
            · 
              by_cases h160 : i < 21358
              · 
                by_cases h161 : i < 21357
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 21357; omega)
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 21358; omega)
              · 
                by_cases h162 : i < 21359
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 21359; omega)
                · 
                  by_cases h163 : i < 21360
                  · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 21360; omega)
                  · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 21361; omega)
            · 
              by_cases h164 : i < 21364
              · 
                by_cases h165 : i < 21362
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 21362; omega)
                · 
                  by_cases h166 : i < 21363
                  · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 21363; omega)
                  · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 21364; omega)
              · 
                by_cases h167 : i < 21366
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 21366; omega)
                · 
                  by_cases h168 : i < 21367
                  · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 21367; omega)
                  · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 21368; omega)
  · 
    by_cases h169 : i < 21480
    · 
      by_cases h170 : i < 21431
      · 
        by_cases h171 : i < 21397
        · 
          by_cases h172 : i < 21383
          · 
            by_cases h173 : i < 21377
            · 
              by_cases h174 : i < 21371
              · 
                by_cases h175 : i < 21370
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 21370; omega)
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 21371; omega)
              · 
                by_cases h176 : i < 21373
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 21373; omega)
                · 
                  by_cases h177 : i < 21376
                  · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 21376; omega)
                  · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 21377; omega)
            · 
              by_cases h178 : i < 21379
              · 
                by_cases h179 : i < 21378
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 21378; omega)
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 21379; omega)
              · 
                by_cases h180 : i < 21381
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 21381; omega)
                · 
                  by_cases h181 : i < 21382
                  · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 21382; omega)
                  · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 21383; omega)
          · 
            by_cases h182 : i < 21391
            · 
              by_cases h183 : i < 21386
              · 
                by_cases h184 : i < 21385
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 21385; omega)
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 21386; omega)
              · 
                by_cases h185 : i < 21387
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 21387; omega)
                · 
                  by_cases h186 : i < 21389
                  · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 21389; omega)
                  · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 21391; omega)
            · 
              by_cases h187 : i < 21394
              · 
                by_cases h188 : i < 21392
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 21392; omega)
                · 
                  by_cases h189 : i < 21393
                  · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 21393; omega)
                  · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 21394; omega)
              · 
                by_cases h190 : i < 21395
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 21395; omega)
                · 
                  by_cases h191 : i < 21396
                  · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 21396; omega)
                  · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 21397; omega)
        · 
          by_cases h192 : i < 21413
          · 
            by_cases h193 : i < 21403
            · 
              by_cases h194 : i < 21399
              · 
                by_cases h195 : i < 21398
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 21398; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 21399; omega)
              · 
                by_cases h196 : i < 21400
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 21400; omega)
                · 
                  by_cases h197 : i < 21401
                  · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 21401; omega)
                  · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 21403; omega)
            · 
              by_cases h198 : i < 21407
              · 
                by_cases h199 : i < 21405
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 21405; omega)
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 21407; omega)
              · 
                by_cases h200 : i < 21409
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 21409; omega)
                · 
                  by_cases h201 : i < 21411
                  · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 21411; omega)
                  · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 21413; omega)
          · 
            by_cases h202 : i < 21421
            · 
              by_cases h203 : i < 21417
              · 
                by_cases h204 : i < 21415
                · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 21415; omega)
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 21417; omega)
              · 
                by_cases h205 : i < 21419
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 21419; omega)
                · 
                  by_cases h206 : i < 21420
                  · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 21420; omega)
                  · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 21421; omega)
            · 
              by_cases h207 : i < 21426
              · 
                by_cases h208 : i < 21422
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 21422; omega)
                · 
                  by_cases h209 : i < 21424
                  · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 21424; omega)
                  · exact nar_step_of_checkSlice sl207_ok i (by omega) (by change i < 21426; omega)
              · 
                by_cases h210 : i < 21428
                · exact nar_step_of_checkSlice sl208_ok i (by omega) (by change i < 21428; omega)
                · 
                  by_cases h211 : i < 21430
                  · exact nar_step_of_checkSlice sl209_ok i (by omega) (by change i < 21430; omega)
                  · exact nar_step_of_checkSlice sl210_ok i (by omega) (by change i < 21431; omega)
      · 
        by_cases h212 : i < 21456
        · 
          by_cases h213 : i < 21441
          · 
            by_cases h214 : i < 21436
            · 
              by_cases h215 : i < 21433
              · 
                by_cases h216 : i < 21432
                · exact nar_step_of_checkSlice sl211_ok i (by omega) (by change i < 21432; omega)
                · exact nar_step_of_checkSlice sl212_ok i (by omega) (by change i < 21433; omega)
              · 
                by_cases h217 : i < 21434
                · exact nar_step_of_checkSlice sl213_ok i (by omega) (by change i < 21434; omega)
                · 
                  by_cases h218 : i < 21435
                  · exact nar_step_of_checkSlice sl214_ok i (by omega) (by change i < 21435; omega)
                  · exact nar_step_of_checkSlice sl215_ok i (by omega) (by change i < 21436; omega)
            · 
              by_cases h219 : i < 21438
              · 
                by_cases h220 : i < 21437
                · exact nar_step_of_checkSlice sl216_ok i (by omega) (by change i < 21437; omega)
                · exact nar_step_of_checkSlice sl217_ok i (by omega) (by change i < 21438; omega)
              · 
                by_cases h221 : i < 21439
                · exact nar_step_of_checkSlice sl218_ok i (by omega) (by change i < 21439; omega)
                · 
                  by_cases h222 : i < 21440
                  · exact nar_step_of_checkSlice sl219_ok i (by omega) (by change i < 21440; omega)
                  · exact nar_step_of_checkSlice sl220_ok i (by omega) (by change i < 21441; omega)
          · 
            by_cases h223 : i < 21449
            · 
              by_cases h224 : i < 21443
              · 
                by_cases h225 : i < 21442
                · exact nar_step_of_checkSlice sl221_ok i (by omega) (by change i < 21442; omega)
                · exact nar_step_of_checkSlice sl222_ok i (by omega) (by change i < 21443; omega)
              · 
                by_cases h226 : i < 21445
                · exact nar_step_of_checkSlice sl223_ok i (by omega) (by change i < 21445; omega)
                · 
                  by_cases h227 : i < 21447
                  · exact nar_step_of_checkSlice sl224_ok i (by omega) (by change i < 21447; omega)
                  · exact nar_step_of_checkSlice sl225_ok i (by omega) (by change i < 21449; omega)
            · 
              by_cases h228 : i < 21452
              · 
                by_cases h229 : i < 21450
                · exact nar_step_of_checkSlice sl226_ok i (by omega) (by change i < 21450; omega)
                · 
                  by_cases h230 : i < 21451
                  · exact nar_step_of_checkSlice sl227_ok i (by omega) (by change i < 21451; omega)
                  · exact nar_step_of_checkSlice sl228_ok i (by omega) (by change i < 21452; omega)
              · 
                by_cases h231 : i < 21453
                · exact nar_step_of_checkSlice sl229_ok i (by omega) (by change i < 21453; omega)
                · 
                  by_cases h232 : i < 21454
                  · exact nar_step_of_checkSlice sl230_ok i (by omega) (by change i < 21454; omega)
                  · exact nar_step_of_checkSlice sl231_ok i (by omega) (by change i < 21456; omega)
        · 
          by_cases h233 : i < 21469
          · 
            by_cases h234 : i < 21463
            · 
              by_cases h235 : i < 21458
              · 
                by_cases h236 : i < 21457
                · exact nar_step_of_checkSlice sl232_ok i (by omega) (by change i < 21457; omega)
                · exact nar_step_of_checkSlice sl233_ok i (by omega) (by change i < 21458; omega)
              · 
                by_cases h237 : i < 21459
                · exact nar_step_of_checkSlice sl234_ok i (by omega) (by change i < 21459; omega)
                · 
                  by_cases h238 : i < 21461
                  · exact nar_step_of_checkSlice sl235_ok i (by omega) (by change i < 21461; omega)
                  · exact nar_step_of_checkSlice sl236_ok i (by omega) (by change i < 21463; omega)
            · 
              by_cases h239 : i < 21465
              · 
                by_cases h240 : i < 21464
                · exact nar_step_of_checkSlice sl237_ok i (by omega) (by change i < 21464; omega)
                · exact nar_step_of_checkSlice sl238_ok i (by omega) (by change i < 21465; omega)
              · 
                by_cases h241 : i < 21467
                · exact nar_step_of_checkSlice sl239_ok i (by omega) (by change i < 21467; omega)
                · 
                  by_cases h242 : i < 21468
                  · exact nar_step_of_checkSlice sl240_ok i (by omega) (by change i < 21468; omega)
                  · exact nar_step_of_checkSlice sl241_ok i (by omega) (by change i < 21469; omega)
          · 
            by_cases h243 : i < 21474
            · 
              by_cases h244 : i < 21471
              · 
                by_cases h245 : i < 21470
                · exact nar_step_of_checkSlice sl242_ok i (by omega) (by change i < 21470; omega)
                · exact nar_step_of_checkSlice sl243_ok i (by omega) (by change i < 21471; omega)
              · 
                by_cases h246 : i < 21472
                · exact nar_step_of_checkSlice sl244_ok i (by omega) (by change i < 21472; omega)
                · 
                  by_cases h247 : i < 21473
                  · exact nar_step_of_checkSlice sl245_ok i (by omega) (by change i < 21473; omega)
                  · exact nar_step_of_checkSlice sl246_ok i (by omega) (by change i < 21474; omega)
            · 
              by_cases h248 : i < 21477
              · 
                by_cases h249 : i < 21475
                · exact nar_step_of_checkSlice sl247_ok i (by omega) (by change i < 21475; omega)
                · 
                  by_cases h250 : i < 21476
                  · exact nar_step_of_checkSlice sl248_ok i (by omega) (by change i < 21476; omega)
                  · exact nar_step_of_checkSlice sl249_ok i (by omega) (by change i < 21477; omega)
              · 
                by_cases h251 : i < 21478
                · exact nar_step_of_checkSlice sl250_ok i (by omega) (by change i < 21478; omega)
                · 
                  by_cases h252 : i < 21479
                  · exact nar_step_of_checkSlice sl251_ok i (by omega) (by change i < 21479; omega)
                  · exact nar_step_of_checkSlice sl252_ok i (by omega) (by change i < 21480; omega)
    · 
      by_cases h253 : i < 21529
      · 
        by_cases h254 : i < 21506
        · 
          by_cases h255 : i < 21492
          · 
            by_cases h256 : i < 21485
            · 
              by_cases h257 : i < 21482
              · 
                by_cases h258 : i < 21481
                · exact nar_step_of_checkSlice sl253_ok i (by omega) (by change i < 21481; omega)
                · exact nar_step_of_checkSlice sl254_ok i (by omega) (by change i < 21482; omega)
              · 
                by_cases h259 : i < 21483
                · exact nar_step_of_checkSlice sl255_ok i (by omega) (by change i < 21483; omega)
                · 
                  by_cases h260 : i < 21484
                  · exact nar_step_of_checkSlice sl256_ok i (by omega) (by change i < 21484; omega)
                  · exact nar_step_of_checkSlice sl257_ok i (by omega) (by change i < 21485; omega)
            · 
              by_cases h261 : i < 21487
              · 
                by_cases h262 : i < 21486
                · exact nar_step_of_checkSlice sl258_ok i (by omega) (by change i < 21486; omega)
                · exact nar_step_of_checkSlice sl259_ok i (by omega) (by change i < 21487; omega)
              · 
                by_cases h263 : i < 21488
                · exact nar_step_of_checkSlice sl260_ok i (by omega) (by change i < 21488; omega)
                · 
                  by_cases h264 : i < 21490
                  · exact nar_step_of_checkSlice sl261_ok i (by omega) (by change i < 21490; omega)
                  · exact nar_step_of_checkSlice sl262_ok i (by omega) (by change i < 21492; omega)
          · 
            by_cases h265 : i < 21500
            · 
              by_cases h266 : i < 21496
              · 
                by_cases h267 : i < 21494
                · exact nar_step_of_checkSlice sl263_ok i (by omega) (by change i < 21494; omega)
                · exact nar_step_of_checkSlice sl264_ok i (by omega) (by change i < 21496; omega)
              · 
                by_cases h268 : i < 21498
                · exact nar_step_of_checkSlice sl265_ok i (by omega) (by change i < 21498; omega)
                · 
                  by_cases h269 : i < 21499
                  · exact nar_step_of_checkSlice sl266_ok i (by omega) (by change i < 21499; omega)
                  · exact nar_step_of_checkSlice sl267_ok i (by omega) (by change i < 21500; omega)
            · 
              by_cases h270 : i < 21503
              · 
                by_cases h271 : i < 21501
                · exact nar_step_of_checkSlice sl268_ok i (by omega) (by change i < 21501; omega)
                · 
                  by_cases h272 : i < 21502
                  · exact nar_step_of_checkSlice sl269_ok i (by omega) (by change i < 21502; omega)
                  · exact nar_step_of_checkSlice sl270_ok i (by omega) (by change i < 21503; omega)
              · 
                by_cases h273 : i < 21504
                · exact nar_step_of_checkSlice sl271_ok i (by omega) (by change i < 21504; omega)
                · 
                  by_cases h274 : i < 21505
                  · exact nar_step_of_checkSlice sl272_ok i (by omega) (by change i < 21505; omega)
                  · exact nar_step_of_checkSlice sl273_ok i (by omega) (by change i < 21506; omega)
        · 
          by_cases h275 : i < 21518
          · 
            by_cases h276 : i < 21513
            · 
              by_cases h277 : i < 21508
              · 
                by_cases h278 : i < 21507
                · exact nar_step_of_checkSlice sl274_ok i (by omega) (by change i < 21507; omega)
                · exact nar_step_of_checkSlice sl275_ok i (by omega) (by change i < 21508; omega)
              · 
                by_cases h279 : i < 21510
                · exact nar_step_of_checkSlice sl276_ok i (by omega) (by change i < 21510; omega)
                · 
                  by_cases h280 : i < 21512
                  · exact nar_step_of_checkSlice sl277_ok i (by omega) (by change i < 21512; omega)
                  · exact nar_step_of_checkSlice sl278_ok i (by omega) (by change i < 21513; omega)
            · 
              by_cases h281 : i < 21515
              · 
                by_cases h282 : i < 21514
                · exact nar_step_of_checkSlice sl279_ok i (by omega) (by change i < 21514; omega)
                · exact nar_step_of_checkSlice sl280_ok i (by omega) (by change i < 21515; omega)
              · 
                by_cases h283 : i < 21516
                · exact nar_step_of_checkSlice sl281_ok i (by omega) (by change i < 21516; omega)
                · 
                  by_cases h284 : i < 21517
                  · exact nar_step_of_checkSlice sl282_ok i (by omega) (by change i < 21517; omega)
                  · exact nar_step_of_checkSlice sl283_ok i (by omega) (by change i < 21518; omega)
          · 
            by_cases h285 : i < 21523
            · 
              by_cases h286 : i < 21520
              · 
                by_cases h287 : i < 21519
                · exact nar_step_of_checkSlice sl284_ok i (by omega) (by change i < 21519; omega)
                · exact nar_step_of_checkSlice sl285_ok i (by omega) (by change i < 21520; omega)
              · 
                by_cases h288 : i < 21521
                · exact nar_step_of_checkSlice sl286_ok i (by omega) (by change i < 21521; omega)
                · 
                  by_cases h289 : i < 21522
                  · exact nar_step_of_checkSlice sl287_ok i (by omega) (by change i < 21522; omega)
                  · exact nar_step_of_checkSlice sl288_ok i (by omega) (by change i < 21523; omega)
            · 
              by_cases h290 : i < 21526
              · 
                by_cases h291 : i < 21524
                · exact nar_step_of_checkSlice sl289_ok i (by omega) (by change i < 21524; omega)
                · 
                  by_cases h292 : i < 21525
                  · exact nar_step_of_checkSlice sl290_ok i (by omega) (by change i < 21525; omega)
                  · exact nar_step_of_checkSlice sl291_ok i (by omega) (by change i < 21526; omega)
              · 
                by_cases h293 : i < 21527
                · exact nar_step_of_checkSlice sl292_ok i (by omega) (by change i < 21527; omega)
                · 
                  by_cases h294 : i < 21528
                  · exact nar_step_of_checkSlice sl293_ok i (by omega) (by change i < 21528; omega)
                  · exact nar_step_of_checkSlice sl294_ok i (by omega) (by change i < 21529; omega)
      · 
        by_cases h295 : i < 21564
        · 
          by_cases h296 : i < 21540
          · 
            by_cases h297 : i < 21534
            · 
              by_cases h298 : i < 21531
              · 
                by_cases h299 : i < 21530
                · exact nar_step_of_checkSlice sl295_ok i (by omega) (by change i < 21530; omega)
                · exact nar_step_of_checkSlice sl296_ok i (by omega) (by change i < 21531; omega)
              · 
                by_cases h300 : i < 21532
                · exact nar_step_of_checkSlice sl297_ok i (by omega) (by change i < 21532; omega)
                · 
                  by_cases h301 : i < 21533
                  · exact nar_step_of_checkSlice sl298_ok i (by omega) (by change i < 21533; omega)
                  · exact nar_step_of_checkSlice sl299_ok i (by omega) (by change i < 21534; omega)
            · 
              by_cases h302 : i < 21536
              · 
                by_cases h303 : i < 21535
                · exact nar_step_of_checkSlice sl300_ok i (by omega) (by change i < 21535; omega)
                · exact nar_step_of_checkSlice sl301_ok i (by omega) (by change i < 21536; omega)
              · 
                by_cases h304 : i < 21537
                · exact nar_step_of_checkSlice sl302_ok i (by omega) (by change i < 21537; omega)
                · 
                  by_cases h305 : i < 21538
                  · exact nar_step_of_checkSlice sl303_ok i (by omega) (by change i < 21538; omega)
                  · exact nar_step_of_checkSlice sl304_ok i (by omega) (by change i < 21540; omega)
          · 
            by_cases h306 : i < 21550
            · 
              by_cases h307 : i < 21544
              · 
                by_cases h308 : i < 21542
                · exact nar_step_of_checkSlice sl305_ok i (by omega) (by change i < 21542; omega)
                · exact nar_step_of_checkSlice sl306_ok i (by omega) (by change i < 21544; omega)
              · 
                by_cases h309 : i < 21546
                · exact nar_step_of_checkSlice sl307_ok i (by omega) (by change i < 21546; omega)
                · 
                  by_cases h310 : i < 21548
                  · exact nar_step_of_checkSlice sl308_ok i (by omega) (by change i < 21548; omega)
                  · exact nar_step_of_checkSlice sl309_ok i (by omega) (by change i < 21550; omega)
            · 
              by_cases h311 : i < 21557
              · 
                by_cases h312 : i < 21552
                · exact nar_step_of_checkSlice sl310_ok i (by omega) (by change i < 21552; omega)
                · 
                  by_cases h313 : i < 21554
                  · exact nar_step_of_checkSlice sl311_ok i (by omega) (by change i < 21554; omega)
                  · exact nar_step_of_checkSlice sl312_ok i (by omega) (by change i < 21557; omega)
              · 
                by_cases h314 : i < 21560
                · exact nar_step_of_checkSlice sl313_ok i (by omega) (by change i < 21560; omega)
                · 
                  by_cases h315 : i < 21562
                  · exact nar_step_of_checkSlice sl314_ok i (by omega) (by change i < 21562; omega)
                  · exact nar_step_of_checkSlice sl315_ok i (by omega) (by change i < 21564; omega)
        · 
          by_cases h316 : i < 21587
          · 
            by_cases h317 : i < 21575
            · 
              by_cases h318 : i < 21568
              · 
                by_cases h319 : i < 21566
                · exact nar_step_of_checkSlice sl316_ok i (by omega) (by change i < 21566; omega)
                · exact nar_step_of_checkSlice sl317_ok i (by omega) (by change i < 21568; omega)
              · 
                by_cases h320 : i < 21571
                · exact nar_step_of_checkSlice sl318_ok i (by omega) (by change i < 21571; omega)
                · 
                  by_cases h321 : i < 21573
                  · exact nar_step_of_checkSlice sl319_ok i (by omega) (by change i < 21573; omega)
                  · exact nar_step_of_checkSlice sl320_ok i (by omega) (by change i < 21575; omega)
            · 
              by_cases h322 : i < 21581
              · 
                by_cases h323 : i < 21577
                · exact nar_step_of_checkSlice sl321_ok i (by omega) (by change i < 21577; omega)
                · 
                  by_cases h324 : i < 21579
                  · exact nar_step_of_checkSlice sl322_ok i (by omega) (by change i < 21579; omega)
                  · exact nar_step_of_checkSlice sl323_ok i (by omega) (by change i < 21581; omega)
              · 
                by_cases h325 : i < 21583
                · exact nar_step_of_checkSlice sl324_ok i (by omega) (by change i < 21583; omega)
                · 
                  by_cases h326 : i < 21585
                  · exact nar_step_of_checkSlice sl325_ok i (by omega) (by change i < 21585; omega)
                  · exact nar_step_of_checkSlice sl326_ok i (by omega) (by change i < 21587; omega)
          · 
            by_cases h327 : i < 21596
            · 
              by_cases h328 : i < 21592
              · 
                by_cases h329 : i < 21589
                · exact nar_step_of_checkSlice sl327_ok i (by omega) (by change i < 21589; omega)
                · exact nar_step_of_checkSlice sl328_ok i (by omega) (by change i < 21592; omega)
              · 
                by_cases h330 : i < 21593
                · exact nar_step_of_checkSlice sl329_ok i (by omega) (by change i < 21593; omega)
                · 
                  by_cases h331 : i < 21594
                  · exact nar_step_of_checkSlice sl330_ok i (by omega) (by change i < 21594; omega)
                  · exact nar_step_of_checkSlice sl331_ok i (by omega) (by change i < 21596; omega)
            · 
              by_cases h332 : i < 21602
              · 
                by_cases h333 : i < 21598
                · exact nar_step_of_checkSlice sl332_ok i (by omega) (by change i < 21598; omega)
                · 
                  by_cases h334 : i < 21600
                  · exact nar_step_of_checkSlice sl333_ok i (by omega) (by change i < 21600; omega)
                  · exact nar_step_of_checkSlice sl334_ok i (by omega) (by change i < 21602; omega)
              · 
                by_cases h335 : i < 21604
                · exact nar_step_of_checkSlice sl335_ok i (by omega) (by change i < 21604; omega)
                · 
                  by_cases h336 : i < 21606
                  · exact nar_step_of_checkSlice sl336_ok i (by omega) (by change i < 21606; omega)
                  · exact nar_step_of_checkSlice sl337_ok i (by omega) (by change i < 21608; omega)

end NarP50

end XYXAvoid
