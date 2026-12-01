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
# Shared Narayana Library Verification Part 51 (states 21608..21988)
-/

@[expose] public section

namespace XYXAvoid

section NarP51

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
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21036 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2348 2 0 3 0 [4,3,0,2,9])) (DF 0) (DF 0) (SB (SW 721 2 0 0 0 [4,3,3,1])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 10145 3 1 2 0 [2,7,8,9,0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21037 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2854 2 0 3 0 [3,6,5,7,0,2])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [3,7,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10144 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 21608 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21038 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 8981 1 0 2 0 [8,5,3,4,2,1,9,6,7])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2349 2 0 3 0 [4,3,0,2,9])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10173 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21039 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11161 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10185 2 1 3 0 [1,6,7,0,4,3,5,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 21610 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21040 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 8798 1 0 2 0 [8,3,4,7,2,1,9,5,6])) (DG 6 0)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10186 2 1 3 0 [1,5,6,0,4,3,2,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21041 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 8762 1 0 2 0 [8,4,3,2,1,9,6,5,7])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2508 0 2 3 0 [3,0,1,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10141 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 21612 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21042 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 9 1) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11116 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DR 9)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2475 3 0 2 0 [4,7,9,0,1])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10149 2 1 3 0 [1,5,6,0,3,4,2,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21043 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (BS 3 (DG 7 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 8986 1 2 0 0 [9,4,3,7,5,8,0,1,2])) (DG 7 0)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2344 2 3 0 0 [3,7,4,8,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10140 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 21614 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21044 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 21067 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 4358 0 1 3 0 [5,1,0,3,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10150 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 10161 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (SB (SW 2343 2 0 3 0 [3,5,2,0,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21045 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 12095 0 1 2 3 [0,1,3,4,5,6,7,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 740 0 3 0 0 [5,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 21616 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21046 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10182 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 6) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 2348 3 0 2 0 [4,2,0,1,6])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [3,6,4])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21047 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (BS 3 (DG 6 0) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 8980 1 0 2 0 [8,4,2,3,7,1,9,5,6])) (DG 6 0)) (DG 1 0))) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10175 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 2344 2 3 0 0 [3,6,4,7,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 21618 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21048 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 3 (BP 3 (DG 3 1) (DN (SW 21068 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 4383 0 2 3 0 [2,0,1,5,6,7,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10136 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 10139 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 1074 3 1 0 0 [6,9,8,5,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21049 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 12096 0 1 2 3 [0,1,3,4,5,6,7,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 740 0 3 0 0 [4,6,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl6_ok : checkNarSlice certNarTbl 21620 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21050 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (BS 3 (DG 6 0) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 2348 3 0 2 0 [3,2,0,1,6])) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 447 3 0 0 0 [3,7,0])) (DR 3)) (DL 3)) (DG 5 0)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10146 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21051 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 3 (DG 6 0) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 8760 1 0 2 0 [8,3,2,7,1,9,5,4,6])) (DG 6 0)) (DG 1 0))) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2475 3 0 2 0 [3,7,9,0,1])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10142 2 1 3 0 [1,4,5,6,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl7_ok : checkNarSlice certNarTbl 21622 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21067 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1071 2 1 0 0 [1,5,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 1071 2 1 0 0 [9,6,8,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 2431 2 0 3 0 [3,5,2,0,4])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21068 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 744 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3105 2 1 3 0 [1,4,0,3,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 5527 2 1 0 0 [9,6,5,8,3,2,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl8_ok : checkNarSlice certNarTbl 21624 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21052 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8983 1 0 2 0 [8,5,3,4,2,1,9,6,7]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 9002 0 1 3 0 [6,1,0,2,3,4,7,8,9]))) (DG 2 0))) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 2 0 0 [3,0,1,6])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10615 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 21626 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21053 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 8763 1 0 3 0 [5,4,3,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8799 1 0 2 0 [8,3,4,7,2,1,9,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 745 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10618 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 21627 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21054 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8987 1 2 0 0 [9,4,3,7,5,8,0,1,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11122 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0))) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2474 2 0 3 0 [3,5,7,0,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10623 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21055 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11082 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DG 4 0))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10605 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 10609 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (SB (SW 745 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 21628 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21056 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 10999 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21057 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11163 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DR 6)) (DG 4 0))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 10613 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 6) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 745 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 21630 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21058 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11164 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8982 1 0 2 0 [8,4,2,3,7,1,9,5,6]))) (DG 1 0))) (DG 0 0)) (DR 7)))) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 10617 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 745 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21059 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 11079 3 1 0 0 [6,9,8,7,5,3,2,4,0,1]))) (DG 3 0))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10608 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 10610 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))
]
private theorem sl13_ok : checkNarSlice certNarTbl 21632 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21060 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 10996 3 1 0 0 [6,9,8,7,5,3,2,4,0,1]))))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21061 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 8995 1 0 3 0 [5,2,3,4,0,1,6,7,9])) (DR 6)) (DG 3 0))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10614 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3) (DF 3) (DF 3))
]
private theorem sl14_ok : checkNarSlice certNarTbl 21634 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21062 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8761 1 0 2 0 [8,3,2,7,1,9,5,4,6]))) (DG 1 0))) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 8996 1 0 3 0 [5,2,3,4,0,1,6,7,9]))) (DG 3 0))) (DG 0 0)) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 10620 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21063 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 724 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 724 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 3141 3 0 2 0 [4,7,9,2,0,1])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 21636 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21064 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21065 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (SB (SW 724 3 2 0 0 [3,8,9,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2462 1 3 2 0 [0,3,7,9,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 5222 2 1 0 0 [9,6,5,8,3,2,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21066 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl16_ok : checkNarSlice certNarTbl 21638 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21069 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22312 1 3 2 0 [5,4,3,8,9,7,6,0,2,1]))) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 10601 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 11264 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (SB (SW 10136 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11271 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (SB (SW 10135 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11267 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (SB (SW 1074 1 3 0 0 [0,3,5,2,8])) (DF 0) (DF 0) (SB (SW 405 1 2 0 0 [0,4,1])) (SB (SW 11261 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21070 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22421 1 2 3 0 [4,5,3,7,6,8,9,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 1337 1 3 0 0 [0,0,3,5,2,8])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 21641 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21071 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15957 1 2 3 0 [4,5,3,7,9,8,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 7)) (SB (SW 10138 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 1074 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21072 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22437 2 1 3 0 [5,6,4,3,9,8,7,1,0,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 6)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 8)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (SB (SW 1074 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 21643 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21073 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 11264 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11085 1 2 0 0 [8,5,4,3,9,7,6,0,1,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10143 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11385 3 1 0 0 [7,9,8,5,4,3,6,2,0,1]))) (SB (SW 10140 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11368 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11361 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 21645 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21074 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 11271 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11094 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10613 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11276 1 0 3 0 [6,4,3,5,0,1,2,7,8,9]))) (SB (SW 10141 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11286 2 3 0 0 [4,6,7,5,9,8,3,1,2,0]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11373 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 21646 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21075 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 11267 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10949 2 1 0 0 [9,6,5,8,4,3,7,1,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10614 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11282 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 10142 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11289 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11268 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 21647 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21076 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11264 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 10147 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11403 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (SB (SW 10144 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11295 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11277 2 3 1 0 [1,6,7,2,9,8,0,4,5,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21077 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11271 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 10182 3 0 1 0 [7,9,8,2,1,0,6,5,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11274 1 3 0 0 [6,4,5,3,7,9,8,0,2,1]))) (SB (SW 10145 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11280 2 3 0 0 [4,6,7,5,9,8,3,1,2,0]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11263 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 21648 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21078 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 10146 3 1 0 0 [6,9,8,7,5,4,3,2,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 11283 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (SB (SW 10146 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11283 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11267 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11267 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 21650 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21079 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22311 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (SB (SW 10150 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 11359 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (SB (SW 7997 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (SB (SW 405 1 2 0 0 [0,3,1])) (SB (SW 11262 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 10184 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11277 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))) (SB (SW 10148 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11263 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])))
]
private theorem sl24_ok : checkNarSlice certNarTbl 21651 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21080 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (SB (SW 11277 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10961 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 10151 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 11384 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DF 7) (DF 0) (DF 0) (DF 7) (SB (SW 11362 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 10149 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11296 2 0 3 0 [3,5,6,2,1,0,4,9,7,8]))),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21081 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22420 1 2 3 0 [3,4,2,6,5,8,9,7,0,1]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (SB (SW 4251 1 2 3 0 [0,2,3,4,1,8,9])) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl25_ok : checkNarSlice certNarTbl 21652 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21082 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21985 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (DF 5)) (SB (SW 1168 2 3 0 0 [1,6,7,2,2,9])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21083 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (DL 0))) (SB (SW 11242 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11067 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10143 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 10034 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (SB (SW 11337 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11244 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 21654 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21084 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11242 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10147 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 10033 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (SB (SW 349 0 3 0 0 [3,2,5])) (DF 0) (SB (SW 375 0 3 0 0 [3,2,8])) (DF 0) (SB (SW 11336 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 11241 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 21656 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21085 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (DL 0))) (SB (SW 11241 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 10877 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10151 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 7) (SB (SW 11332 2 3 1 0 [1,5,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 10035 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11338 2 0 3 0 [3,5,6,2,1,0,4,9,7,8]))),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21086 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21984 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1)) (SB (SW 6470 2 3 1 0 [1,6,9,7,8,0,3,4,2])) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4))
]
private theorem sl28_ok : checkNarSlice certNarTbl 21657 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 21087 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 2607 2 3 0 0 [7,5,8,1,2]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 773 2 3 0 0 [1,5,7,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 21088 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12303 3 1 2 0 [8,9,5,4,3,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 773 2 3 0 0 [1,6,7,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21089 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16404 3 1 2 0 [8,9,7,4,3,6,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (SB (SW 773 3 2 0 0 [2,7,9,1])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 21659 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 21090 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16383 2 1 3 0 [6,7,4,5,3,8,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 1337 1 2 0 0 [0,0,3,4,1,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21091 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 11040 2 0 1 0 [9,7,6,1,2,0,8,4,3,5]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 10278 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 21662 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21092 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 11013 2 1 0 0 [9,7,6,4,5,3,8,1,0,2]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21093 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 8872 2 1 0 0 [9,6,5,8,4,3,7,1,2]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21094 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (DN (SW 8869 2 1 0 0 [9,7,6,5,8,4,3,1,2]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 6)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 21664 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21095 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 9) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 8764 1 2 0 0 [8,4,3,9,5,7,0,1,2]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21096 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 8766 1 2 0 0 [9,4,3,7,5,8,0,1,2]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21097 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 10159 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 21667 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21098 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21099 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 6 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21100 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 6) (DF 0) (DF 6)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21101 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 21670 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21102 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22418 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 3277 2 3 1 0 [1,5,6,0,3,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 10158 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21103 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22731 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 4529 2 1 3 0 [1,0,2,4,9,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl34_ok : checkNarSlice certNarTbl 21674 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21104 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 11037 2 0 1 0 [9,6,5,7,1,0,8,3,2,4]))))) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 10160 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21105 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22419 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (SB (SW 10887 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl35_ok : checkNarSlice certNarTbl 21676 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21106 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 22732 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (DL 0))) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 4529 2 1 3 0 [1,0,2,3,9,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21107 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0)))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 5 1) (BP 2 (DG 1 1) (DN (SW 11004 2 1 0 0 [9,6,5,4,8,3,2,7,1,0]))))) (DG 0 0)) (DR 7)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl36_ok : checkNarSlice certNarTbl 21678 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21108 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 11101 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10143 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 10279 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 21109 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10147 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 10162 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (SB (SW 349 0 3 0 0 [3,2,5])) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 21680 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21110 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 22702 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (DL 0))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 4365 2 1 3 0 [1,0,2,4,9,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21111 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))) (DL 0))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 11100 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DG 1 1)))) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 10151 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 10163 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl38_ok : checkNarSlice certNarTbl 21682 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21112 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11276 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11115 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11385 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11229 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10167 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11394 3 2 0 0 [5,8,9,4,7,6,3,2,1,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11366 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 21684 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21113 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11282 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 11118 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11368 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11132 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 10168 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11396 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11285 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 21685 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21114 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11289 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11125 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11286 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 10968 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10668 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11391 2 3 0 0 [3,6,7,5,4,9,8,1,2,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11369 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 21686 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21115 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11403 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11230 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11276 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 10169 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11402 2 0 3 0 [4,6,7,3,1,0,2,5,9,8]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11364 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21116 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11274 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11111 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11385 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 10170 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11400 2 3 0 0 [4,6,7,5,9,8,3,1,2,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11275 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 21687 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21117 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11283 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11119 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10171 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11401 2 3 0 0 [4,5,6,9,8,7,3,1,2,0]))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11368 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11286 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21118 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11295 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 11131 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11282 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 10172 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 0) (DF 6) (DF 0) (DF 6) (DF 0) (SB (SW 11405 0 2 3 0 [3,0,1,2,5,6,7,4,9,8]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11279 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 21689 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21119 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11280 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 10964 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11289 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 10183 3 0 2 0 [4,9,8,2,0,1,3,7,5,6])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11398 2 3 0 0 [3,6,7,5,4,9,8,1,2,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11296 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 21691 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21120 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11359 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11086 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DG 4 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11363 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 10185 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11364 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (SB (SW 10173 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11275 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])))
]
private theorem sl45_ok : checkNarSlice certNarTbl 21692 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21121 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11384 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 11231 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11364 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 11112 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11367 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 10174 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11390 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])))
]
private theorem sl46_ok : checkNarSlice certNarTbl 21693 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21122 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11263 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 11084 3 1 0 0 [6,9,8,7,5,3,2,4,0,1]))) (DG 3 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10175 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11365 3 0 2 0 [3,8,7,9,2,0,1,6,4,5]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11272 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0)) (SB (SW 10186 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 11279 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])))
]
private theorem sl47_ok : checkNarSlice certNarTbl 21694 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21123 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11279 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 10963 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 11296 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 11133 1 0 3 0 [5,2,3,4,0,1,6,8,7,9]))) (DG 3 0))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 10176 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 11392 3 2 0 0 [3,8,9,7,6,5,4,2,1,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11288 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21124 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 6) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 11005 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4))
]
private theorem sl48_ok : checkNarSlice certNarTbl 21695 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 21125 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 6) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 5987 1 3 0 0 [5,3,6,9,7,4,0,1]))))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21126 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11274 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11403 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 10178 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (SB (SW 349 0 2 0 0 [3,1,4])) (DF 0) (SB (SW 375 0 3 0 0 [3,2,8])) (DF 0) (SB (SW 11406 0 2 3 0 [3,0,1,2,4,6,7,5,9,8]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11273 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 21697 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21127 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11283 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 10179 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (SB (SW 349 0 2 0 0 [3,1,4])) (DF 0) (SB (SW 375 0 2 0 0 [3,1,5])) (DF 0) (SB (SW 11407 0 2 3 0 [3,0,1,2,4,5,6,7,9,8]))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11295 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11280 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21128 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11359 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11359 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 10180 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 11273 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (SB (SW 10180 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11273 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])))
]
private theorem sl50_ok : checkNarSlice certNarTbl 21699 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21129 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 11273 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 11110 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11384 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11365 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 10181 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 11397 3 2 0 0 [4,8,9,7,3,6,5,2,1,0]))),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 4 1) (DN (SW 21130 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4))
]
private theorem sl51_ok : checkNarSlice certNarTbl 21701 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21131 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 2607 2 3 0 0 [7,5,8,1,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (SB (SW 773 2 3 0 0 [1,5,7,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21132 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12283 1 3 2 0 [5,4,3,8,9,0,2,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0)) (SB (SW 773 2 3 0 0 [1,6,7,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 21703 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21133 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16173 3 1 2 0 [8,9,7,4,3,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (SB (SW 773 3 2 0 0 [2,7,9,1])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 2003 0 3 2 0 [2,1,9])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21134 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12125 1 3 2 0 [5,4,3,6,7,0,2,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 506 3 0 0 0 [9,8,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (SB (SW 1168 1 2 0 0 [0,3,4,1,1,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 21705 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21135 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 11041 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10278 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21136 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 10992 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 21707 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21137 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 8867 2 1 0 0 [9,6,5,8,4,3,7,1,2])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21138 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 8864 2 1 0 0 [9,7,6,5,8,4,3,1,2])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 21709 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21140 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 7 0)) (BP 2 (DG 1 1) (DN (SW 8458 1 2 0 0 [9,3,6,7,5,8,0,1,2])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 9 0)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21139 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 9) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 8456 1 2 0 0 [8,3,9,6,5,7,0,1,2])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 21711 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 2043 2 0 3 0 [6,7,2])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21141 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (SB (SW 349 0 3 0 0 [6,2,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 341 0 3 0 0 [6,2,9])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10159 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11483 0 1 3 2 [0,2,1,4,9])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21142 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 448 3 0 0 0 [7,8,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 341 3 0 0 0 [7,8,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DL 6))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 21713 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11483 0 1 3 2 [0,2,1,4,9])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21143 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 448 3 0 0 0 [6,7,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 341 3 0 0 0 [6,7,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DL 5))) (DL 0)))) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 2043 2 0 3 0 [5,7,2])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21144 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))) (DL 0))) (SB (SW 349 0 3 0 0 [5,2,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 341 0 3 0 0 [5,2,9])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DL 6))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 21715 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 2043 2 0 3 0 [5,7,2])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21145 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (SB (SW 349 0 3 0 0 [5,2,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 341 3 0 0 0 [7,8,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DL 6))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 21146 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 22511 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (SB (SW 3509 1 3 2 0 [0,2,4,8,7,9,1])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 21717 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21147 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 11038 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10160 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 21148 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 22561 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (DL 0))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (SB (SW 3509 1 3 2 0 [0,2,3,8,7,9,1])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1))
]
private theorem sl60_ok : checkNarSlice certNarTbl 21719 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21149 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 3 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 10983 2 1 0 0 [9,6,5,4,8,3,2,7,1,0])))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21150 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 11173 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10152 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10279 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 21721 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 11628 0 1 2 3 [0,1,3,4,6,7]))) (BP 3 (DG 4 1) (DN (SW 21151 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DN (SW 21964 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (SB (SW 4638 3 1 2 0 [7,8,9,4,2,3,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 721 0 2 0 0 [7,9,9,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21152 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 11172 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 10155 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10163 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 21723 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21153 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11323 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10876 1 0 2 0 [8,5,3,4,0,2,1,9,6,7]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11389 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11232 0 1 3 0 [6,1,0,2,3,4,5,7,8,9]))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10167 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11328 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 21725 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21154 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11326 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 11194 1 0 3 0 [5,4,3,0,1,2,6,8,7,9]))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11337 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10899 1 0 2 0 [8,3,4,7,0,2,1,9,5,6]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10168 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11330 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 21726 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21155 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11334 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 11198 1 2 0 0 [9,4,3,6,7,5,8,0,1,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 11331 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 10886 1 3 0 0 [6,3,4,7,9,8,5,0,2,1]))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10668 2 3 0 0 [3,6,7,5,4,9,8,1,2,0])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11339 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 21727 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21156 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11404 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11233 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11323 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10169 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11320 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21157 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11319 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10874 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11389 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10170 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11321 1 3 2 0 [0,3,5,4,2,8,9,1,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 21728 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21158 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11327 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11195 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10531 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11337 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11331 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21159 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11336 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10898 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11326 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (SB (SW 10172 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11324 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 21730 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21160 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11325 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10880 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 11334 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10183 3 0 2 0 [4,9,8,2,0,1,3,7,5,6])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11338 1 3 2 0 [0,4,3,2,9,8,1,6,7,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 21732 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21161 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11388 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 11234 0 1 3 0 [5,1,0,2,3,4,6,7,8,9]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 11320 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 11192 1 0 2 0 [8,4,2,3,7,0,1,9,5,6]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 0))) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11329 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10174 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 21733 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21162 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11324 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 10879 1 0 2 0 [8,3,2,7,0,1,9,5,4,6]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 11338 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 10900 1 0 3 0 [5,2,3,4,0,1,6,8,7,9]))) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10176 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11333 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 21163 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 4 1) (DN (SW 10984 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 21734 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 21164 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DN (SW 10897 1 3 0 0 [5,3,2,6,8,9,7,4,0,1])))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21165 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 11318 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11191 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 11388 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 11322 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10181 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 21736 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 2043 3 0 2 0 [7,9,1]))) (BP 3 (DG 4 1) (DN (SW 21166 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 349 0 2 0 0 [7,1,9])) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 341 0 2 0 0 [7,1,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DL 8))) (DL 0)))) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2056 0 3 2 0 [2,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21171 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10153 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (SB (SW 349 0 3 0 0 [6,2,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 496 0 3 0 0 [0,2,8])) (DF 0) (DF 0) (SB (SW 10162 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 21738 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21172 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10593 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DR 6)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10578 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DG 6 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 6) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10577 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 496 3 0 0 0 [8,7,0])) (DF 0) (DF 0) (SB (SW 10178 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 21740 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21173 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10580 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10581 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 10579 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 496 0 2 0 0 [0,1,5])) (DF 0) (DF 0) (SB (SW 10533 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 21741 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22316 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22297 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 6165 0 1 2 0 [8,2,0,1,3,5,9,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 5446 1 3 0 0 [6,4,5,3,7,8,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 5186 0 2 3 0 [3,0,1,4,6,7,5,8])) (DF 0) (DF 0) (SB (SW 3900 3 0 2 0 [5,8,9,3,2,4,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 4706 1 3 2 0 [0,3,5,4,2,9,1,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22315 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22296 3 0 2 1 [7,9,8,2,1,0,6,5,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 7691 1 0 3 0 [5,4,3,0,1,2,6,8,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 7334 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0) (DF 0) (SB (SW 7198 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 5922 1 0 2 0 [8,3,4,7,0,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 7690 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 21742 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21174 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23736 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 10678 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10464 0 3 1 0 [6,1,2,0,7,9,8,3,5,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10463 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 9692 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (SB (SW 392 1 2 0 0 [0,4,6])) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 21744 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21188 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21197 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DN (SW 21178 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21185 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21421 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23756 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 392 1 2 0 0 [8,4,7])) (SB (SW 688 1 2 0 0 [8,5,4,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7996 2 0 1 0 [9,7,6,2,0,8,4,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 5) (SB (SW 10678 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10468 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10465 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 9693 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 21745 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21197 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21185 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23756 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 409 1 2 0 0 [8,4,9])) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10625 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2472 1 2 0 0 [8,4,3,9,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 5547 0 1 3 0 [6,1,0,2,4,5,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 5546 0 2 3 0 [3,0,1,2,4,7,5,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 9695 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 21746 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21198 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21186 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23755 1 2 0 3 [4,3,5,6,7,0,1,2,9,8])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10444 0 2 1 0 [8,2,1,0,9,7,6,3,4,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8040 2 1 0 0 [9,7,6,4,5,3,8,0,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 4211 3 0 1 0 [7,9,8,2,1,6,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10469 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 0) (DF 0) (DF 2) (SB (SW 4961 1 2 3 0 [0,3,4,5,1,6,2,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 21747 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21199 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21187 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23760 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 409 1 2 0 0 [8,4,9])) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10443 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1002 1 0 0 0 [8,8,3,7,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 4211 3 0 1 0 [6,9,7,2,1,5,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 4193 0 3 2 0 [3,0,2,7,8,9,4])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 2) (SB (SW 2777 1 2 3 0 [0,3,4,2,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 21748 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21191 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21179 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23145 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7996 2 0 1 0 [9,7,6,2,0,8,4,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10473 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10470 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 6441 1 2 3 0 [0,3,4,5,1,6,2,8,9])) (DF 0) (DF 0) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 21749 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21192 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21180 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23189 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6386 0 2 1 0 [8,2,1,0,9,7,6,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10670 3 0 1 0 [7,9,8,2,1,0,6,5,3,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10471 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 0) (DF 0) (DF 2) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 21750 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21193 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21181 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23119 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 2 1 0 0 [9,6,5,8,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 8136 1 0 3 0 [5,4,3,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10472 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 2) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 21751 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21194 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21182 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23751 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10678 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11239 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10477 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10474 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 6442 1 2 3 0 [0,3,4,5,1,6,2,8,9])) (DF 0) (DF 0) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 21752 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21195 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21183 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23750 1 2 0 3 [4,3,5,6,7,0,1,2,9,8])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10464 0 2 1 0 [8,2,1,0,9,7,6,3,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11269 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10680 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10475 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (SB (SW 9696 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 2) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 21753 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21196 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21184 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23759 1 2 0 3 [4,3,5,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10463 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11266 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10682 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10476 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 9698 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 2) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 21754 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21202 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23747 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 7170 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 462 3 1 0 0 [7,8,4])) (DF 0) (DF 0) (DF 7) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 392 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 7875 3 0 2 0 [4,8,7,9,2,0,1,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 21755 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21200 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22947 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 688 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5451 0 2 1 0 [7,1,0,9,6,8,3,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 5548 0 1 3 0 [5,1,0,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (SB (SW 329 1 3 0 0 [0,4,7])) (DF 0) (DF 0) (DF 7) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10478 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 21756 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21201 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23735 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10483 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 7105 1 2 3 0 [0,2,3,4,1,6,8,9,7])) (DF 0) (DF 0) (SB (SW 392 1 2 0 0 [0,3,5])) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10551 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10479 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 21757 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21209 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21205 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23757 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])) (DG 4 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 409 1 2 0 0 [8,3,9])) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10545 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10631 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 4198 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 7) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 5475 3 0 2 0 [4,8,7,2,0,1,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 21758 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21207 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 4 1) (DN (SW 21203 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DN (SW 23117 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5451 0 2 1 0 [7,1,0,9,6,8,3,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10485 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10481 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 21759 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21208 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21204 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23752 1 2 0 3 [3,2,4,5,6,0,1,8,9,7])) (DG 4 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (SB (SW 10551 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11247 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10486 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (SB (SW 6269 1 2 3 0 [2,3,4,5,6,8,9,7])) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10482 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 21760 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (BP 3 (DG 7 1) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21257 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21249 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21340 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21597 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23892 1 0 2 3 [3,4,5,0,1,2,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12051 1 0 3 2 [3,5,4,2,1,8,9])) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10450 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DN (SW 792 1 2 0 0 [5,4,6,7])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 5703 0 1 2 0 [8,2,0,3,5,4,9,7])) (DN (SW 792 1 2 0 0 [5,4,6,7])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 7) (SB (SW 6900 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DF 1) (DF 1) (DF 7) (DF 4) (SB (SW 4211 3 0 1 0 [7,9,8,2,1,6,3])) (DF 1)) (DF 0) (SB (SW 988 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (SB (SW 10489 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 0) (DF 0) (DF 1) (SB (SW 6905 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 21761 sl93 = true := rfl

private def st_21762 : NState := [(NF [0,1,0] [[],[2]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [0,3,0] [[0],[0]] [] [] 7 7),(NF [1,0,1] [[2],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 7 7),(NF [2,3,2] [[0],[0,0]] [] [] 7 7),(NF [3,0,3] [[0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[2,0]] [] [] 7 5),(NF [3,2,3] [[0,0],[0]] [] [] 1 7)]
private def t1 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (BP 3 (DG 6 1) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21258 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21250 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21341 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21603 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23895 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23099 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10447 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DN (SW 730 1 2 0 0 [8,4,9,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 1002 1 0 0 0 [8,8,3,7,2])) (DN (SW 730 1 2 0 0 [8,4,9,6])))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 689 2 1 0 0 [9,6,8,4])))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 6) (SB (SW 6901 1 0 3 0 [5,4,3,0,1,2,6,8,7])) (DF 1) (DF 1) (DF 6) (DF 4) (SB (SW 4211 3 0 1 0 [6,9,7,2,1,5,3])) (DF 1)) (DF 0) (SB (SW 4622 3 0 2 0 [8,7,9,2,0,1,5])) (DF 0) (DF 0) (SB (SW 4191 0 2 3 0 [3,0,1,2,4,6,8])) (DF 0) (DF 0) (DF 0))
private theorem t1_ok : checkNarTree certNarTbl st_21762 1 t1 = true := rfl
private def t0 : NarTree := FR 0 t1 (DF 7) (DF 0) (DF 0) (DF 1) (SB (SW 6909 1 2 3 0 [0,3,4,1,5,6,2,8,9])) (DF 0) (DF 0) (DF 0)
private theorem t0_ok : checkNarTree certNarTbl st_21762 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_21762_ok : ∃ st tr, certNarTbl.get 21762 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21762) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (BP 3 (DG 2 1) (DG 7 1))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21253 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21245 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21268 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21529 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 18245 3 0 2 1 [8,9,2,1,0,6,5,3,4])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 9667 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DG 7 0))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 9) (DF 1) (DF 1) (DF 7) (DF 4) (SB (SW 10670 3 0 1 0 [7,9,8,2,1,0,6,5,3,4])) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 7925 0 3 2 0 [3,0,2,5,8,9,4,7,6])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 21763 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (BP 3 (DG 2 1) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21254 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21246 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21271 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21535 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23176 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 833 0 1 0 0 [7,2,0,8,3])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 6) (DF 9) (DF 1) (DF 1) (DF 6) (DF 4) (SB (SW 8136 1 0 3 0 [5,4,3,1,2,6,8,7,9])) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 10491 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 21764 sl95 = true := rfl

private def st_21765 : NState := [(NF [0,1,0] [[],[2]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [0,3,0] [[0],[2]] [] [] 7 7),(NF [1,0,1] [[2],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2],[0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t3 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21359 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21296 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21314 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21255 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21247 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21290 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21574 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23890 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10468 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11312 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DG 7 0)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 9) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 4522 3 0 1 0 [7,9,8,1,6,5,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 905 0 1 0 0 [7,1,0,6,5])) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 7)))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 4) (SB (SW 10680 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10494 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0))
private theorem t3_ok : checkNarTree certNarTbl st_21765 1 t3 = true := rfl
private def t2 : NarTree := FR 0 t3 (SB (SW 9705 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0)
private theorem t2_ok : checkNarTree certNarTbl st_21765 0 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private theorem st_21765_ok : ∃ st tr, certNarTbl.get 21765 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21765) (tr := t2) rfl (checkNarRoot_of rfl t2_ok)

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21360 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21299 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21317 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21256 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21248 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21293 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21584 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23828 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 9) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10881 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 4) (SB (SW 10682 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)) (DF 2) (SB (SW 10465 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11291 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 6 0)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 6) (DF 6) (DF 1) (DF 1) (DF 6) (DF 4) (DF 6) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 10495 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 9709 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 21766 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21340 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23892 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12051 1 0 2 3 [3,4,5,1,2,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 730 1 2 0 0 [8,4,9,7])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 730 1 2 0 0 [8,4,9,7])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 7) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 792 1 3 0 0 [4,5,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 792 1 3 0 0 [4,5,8,9])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 0) (SB (SW 772 3 2 0 0 [5,8,9,4])) (DF 0) (DF 0) (SB (SW 704 3 2 0 0 [5,8,9,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 3 0 0 [0,3,5,2,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 21767 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21341 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23895 1 0 2 3 [3,4,0,1,2,5,6,8,7,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23099 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 5641 1 0 3 0 [5,3,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 4302 1 0 3 0 [5,3,1,2,6,8,9])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 730 1 2 0 0 [8,4,9,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 730 1 2 0 0 [8,4,9,6])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 689 2 1 0 0 [9,6,8,4])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (DF 6) (DF 1))) (DF 2)) (DF 0) (SB (SW 4623 3 0 2 0 [8,7,9,2,0,1,5])) (DF 0) (DF 0) (SB (SW 704 2 3 0 0 [4,5,6,9])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 21768 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21342 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23980 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 2 1 3 0 [6,7,3,4,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 792 1 2 0 0 [4,3,6,7])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 2 0 0 [4,3,6,7])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 7) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10456 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 5647 1 3 0 0 [6,4,7,9,8,5,0,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 0) (SB (SW 772 2 3 0 0 [3,6,7,4])) (DF 0) (DF 0) (SB (SW 705 2 3 0 0 [3,6,7,9])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 0) (DF 0) (DF 1) (SB (SW 1120 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 21769 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21269 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23225 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 786 3 1 0 0 [9,8,5,4])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 786 3 1 0 0 [9,8,5,4])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10507 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (SB (SW 4963 1 2 3 0 [0,3,4,5,1,7,2,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 21770 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21268 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 18245 3 0 2 1 [8,9,2,1,0,6,5,3,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,5,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,5,9])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 21771 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21271 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23176 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 2 1) (DN (SW 718 3 1 0 0 [6,9,8,5])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 718 3 1 0 0 [6,9,8,5])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [4,5,6])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 21772 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21270 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23228 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,4,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,4,9])))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 355 3 2 0 0 [4,9,6])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 0) (DF 0) (DF 1) (SB (SW 3751 1 3 2 0 [0,3,4,2,9,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 21773 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21273 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17350 3 1 0 2 [9,8,4,3,0,1,7,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 10451 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 3159 1 3 0 0 [6,4,8,5,0,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [3,6,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 21774 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DG 9 0))) (DG 1 1)) (BP 2 (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DN (SW 21272 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23175 3 1 0 2 [8,7,9,4,3,2,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 9) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DG 9 0)) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,4,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,4,9])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 355 3 2 0 0 [4,9,6])) (DF 0) (DF 0) (DF 0)) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 21775 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21315 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21291 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23857 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10455 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 4343 0 1 3 0 [6,1,0,2,4,5,8])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 4211 2 0 1 0 [9,7,6,1,2,8,3])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 707 2 3 0 0 [4,7,5,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (SB (SW 2778 1 2 3 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 21776 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21314 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21290 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23890 1 0 3 2 [3,5,4,0,2,1,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10627 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 5637 1 0 3 0 [6,4,3,5,0,1,2,8])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 5547 0 1 2 0 [8,2,0,1,5,4,9,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 5550 0 2 3 0 [3,0,1,2,4,6,7,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 6449 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 21777 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21317 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21293 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23828 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10629 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 4301 1 0 3 0 [5,3,0,1,2,8,7])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [5,6,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5546 0 1 2 0 [7,2,0,1,8,4,9,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 4727 1 2 3 0 [0,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 21778 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21316 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21292 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23859 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10452 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 1002 1 0 0 0 [6,6,3,5,1])) (DG 2 1))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 4211 2 0 1 0 [9,7,5,1,2,8,3])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 0) (DF 0) (DF 1) (SB (SW 2310 1 2 3 0 [0,3,1,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 21779 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21319 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21295 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23833 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 7) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10453 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 3161 1 0 3 0 [6,5,1,2,9,8])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 4193 0 2 1 0 [8,2,1,5,7,6,9])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [6,7,9])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 21780 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 9 1) (BP 3 (DN (SW 21318 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 9 1) (BP 3 (DN (SW 21294 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23827 3 1 0 2 [8,7,9,4,3,2,0,1,6,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 9) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DN (SW 10454 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 3161 1 0 3 0 [6,5,1,2,8,7])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 776 3 2 0 0 [4,8,9,6])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10469 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 21781 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21345 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23884 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23090 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])) (DG 6 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10460 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5702 3 1 0 0 [6,9,8,7,4,3,5,0])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (SB (SW 2773 1 3 2 0 [0,2,4,7,1,6])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 988 0 2 0 0 [2,0,1,3,5])) (DF 0) (DF 0) (SB (SW 10377 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 21782 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21343 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22973 3 1 0 2 [8,7,9,4,2,3,0,1,6,5]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 10372 3 0 1 0 [6,9,7,8,5,1,0,4,2,3]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 7884 3 1 0 0 [6,9,8,7,4,3,2,5,0]))) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (SB (SW 2525 2 3 1 0 [1,6,7,8,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 4882 0 1 2 0 [7,0,1,8,2,4,3,9])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10508 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 21783 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21387 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21344 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23753 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 7923 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1002 3 0 0 0 [6,6,7,5,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (SB (SW 688 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 4198 0 1 2 0 [7,0,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 7924 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 21784 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21348 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 23893 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 17217 0 1 2 3 [0,1,2,3,4,6,7,8,9])) (DG 6 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 792 1 3 0 0 [3,4,8,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 792 1 3 0 0 [3,4,8,9])) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 730 1 2 0 0 [8,3,9,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 730 1 2 0 0 [8,3,9,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (DF 6) (DF 1))) (DF 4)) (DF 5) (DF 0) (DF 0) (DF 1) (SB (SW 3750 1 2 3 0 [0,2,3,4,1,6,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 772 3 2 0 0 [4,8,9,3])) (DF 0) (DF 0) (SB (SW 704 3 2 0 0 [4,8,9,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 21785 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 21346 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 23173 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 4 1) (DN (SW 786 3 1 0 0 [9,8,4,3])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 4 1) (DN (SW 786 3 1 0 0 [9,8,4,3])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10510 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl116_ok : checkNarSlice certNarTbl 21786 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21388 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21347 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 23825 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10462 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 4310 3 1 0 0 [6,8,7,4,5,0,1])) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 4198 0 1 2 0 [7,0,4,3,9,5,6])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 707 2 3 0 0 [3,6,4,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 21787 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21351 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23889 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23023 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1002 1 3 0 0 [5,5,3,6,9])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1002 1 0 0 0 [5,5,2,4,1])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DN (SW 4338 3 1 0 0 [6,9,8,7,5,3,2])) (DR 6)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (SB (SW 5210 0 2 3 0 [2,1,4,5,3,7,9,8])) (DF 0) (DF 0) (SB (SW 471 3 2 0 0 [8,9,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 2773 1 3 2 0 [0,2,3,7,1,6])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl118_ok : checkNarSlice certNarTbl 21788 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21349 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22974 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 992 3 1 0 0 [6,9,5,5,3]))) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 992 3 1 0 0 [6,9,5,5,3]))) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 373 3 2 0 0 [3,9,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 2525 2 3 1 0 [1,6,7,8,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 4883 0 1 2 0 [7,0,1,8,2,3,9,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl119_ok : checkNarSlice certNarTbl 21789 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21389 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21350 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23754 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (SB (SW 409 1 3 0 0 [5,3,6])) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10457 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1002 1 0 0 0 [5,5,2,4,1])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 4193 0 2 3 0 [2,0,1,4,5,6,3])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 688 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 7952 0 1 2 0 [7,0,1,8,3,9,4,5,6])) (DF 3) (DF 3) (DF 3))
]
private theorem sl120_ok : checkNarSlice certNarTbl 21790 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21354 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 23897 1 0 3 2 [2,3,0,1,8,7,9,5,4,6])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 23100 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 3885 0 1 2 0 [7,0,1,8,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3162 1 0 2 0 [8,7,1,9,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 3)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 730 1 3 0 0 [5,3,6,9])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 730 1 3 0 0 [5,3,6,9])) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 689 3 1 0 0 [6,9,5,3])) (DR 6))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3))) (DF 1)) (DF 0) (SB (SW 3914 0 2 3 0 [2,0,1,4,5,6,3])) (DF 0) (DF 0) (SB (SW 704 3 2 0 0 [3,8,9,6])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 4597 3 1 2 0 [7,8,9,3,2,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 21791 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 21352 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 23174 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DN (SW 373 1 3 0 0 [5,3,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DN (SW 373 1 3 0 0 [5,3,9])))) (DG 0 1)) (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 355 3 2 0 0 [3,9,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl122_ok : checkNarSlice certNarTbl 21792 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21390 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21353 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 23826 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10459 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1002 1 0 0 0 [5,5,2,4,1])) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [5,6,8])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 7952 0 1 2 0 [7,0,1,8,3,9,4,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl123_ok : checkNarSlice certNarTbl 21793 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21259 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23203 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 7926 0 2 3 0 [3,0,1,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21260 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17330 3 1 0 2 [8,7,9,3,4,2,0,1,6])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10157 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 21794 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21261 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17329 2 1 0 3 [6,5,7,3,4,1,0,2,9])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1127 2 3 0 0 [3,6,7,4,9])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21303 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21262 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23554 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 9668 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (SB (SW 10670 2 0 1 0 [9,7,6,1,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [4,7,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 21796 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21302 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21263 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23215 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 4522 3 0 1 0 [7,9,8,1,6,5,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (SB (SW 10473 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10511 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (SB (SW 4728 1 2 3 0 [0,3,4,5,1,7,2,8])) (DF 0) (DF 0) (DF 1) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 21798 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21305 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21264 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23219 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10881 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [4,6,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10470 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 6452 1 2 3 0 [0,3,4,1,6,2,8,9,7])) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 21799 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21304 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21265 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23170 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 833 0 1 0 0 [5,1,0,6,3])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 2) (SB (SW 8136 1 0 2 0 [8,4,3,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1129 3 2 0 0 [4,8,9,7,6])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 21800 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 9 1) (BP 3 (DN (SW 21306 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 9 1) (BP 3 (DN (SW 21267 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23194 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DN (SW 6388 0 1 3 0 [5,1,0,2,6,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 4247 2 0 3 0 [3,5,0,2,4,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10471 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 21801 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21307 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21266 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23169 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 1168 0 3 0 0 [5,1,2,7,7,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (SB (SW 10472 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,7,9])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21276 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23537 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1375 3 2 0 0 [4,4,8,9,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 21802 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21274 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22684 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10513 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21372 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21275 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23178 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 9669 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10554 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10512 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 21804 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 4 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21279 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 23568 2 0 3 1 [5,6,1,0,9,7,8,3,2,4])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 373 1 2 0 0 [8,3,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 373 1 2 0 0 [8,3,6])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 337 3 2 0 0 [4,8,9])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 21277 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 23164 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 7926 0 2 3 0 [2,0,1,3,5,6,4,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 21806 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21373 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21278 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 23558 2 0 3 1 [5,6,1,0,9,7,8,3,2,4])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 9671 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 10554 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,6,8])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 3 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21282 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23162 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10378 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl133_ok : checkNarSlice certNarTbl 21808 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21280 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22608 2 3 1 0 [6,5,4,9,8,7,3,2,1,0]))) (DG 3 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10514 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21374 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21281 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23118 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1074 3 1 0 0 [6,9,8,5,3])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10515 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 10555 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3))
]
private theorem sl134_ok : checkNarSlice certNarTbl 21810 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 3 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21285 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 23177 2 1 0 3 [5,4,6,2,3,1,0,9,8,7])) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 718 2 1 0 0 [9,6,5,8])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 718 2 1 0 0 [9,6,5,8])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 3)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 337 3 2 0 0 [3,8,9])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 21283 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 23165 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10517 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl135_ok : checkNarSlice certNarTbl 21812 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21375 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21284 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 23171 2 1 0 3 [5,4,6,2,3,1,0,9,8,7])) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 833 0 1 0 0 [4,1,0,5,2])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1129 3 2 0 0 [3,8,9,6,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 10555 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl136_ok : checkNarSlice certNarTbl 21814 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21376 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21309 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21308 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21287 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23851 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10680 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11245 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10477 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11314 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10518 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 6454 1 3 2 0 [0,3,5,2,8,9,1,7,6])) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 21815 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21377 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21311 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21310 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21288 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23823 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 10682 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11252 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 10474 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11313 0 1 2 0 [7,2,0,1,8,3,4,9,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10519 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 6454 1 2 3 0 [0,3,4,1,5,6,2,9,7])) (DF 0) (DF 0) (DF 1) (DF 7) (DF 0) (DF 0) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 21816 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21378 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21313 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21312 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21289 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23822 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 10476 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11287 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10475 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11284 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 11199 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0)) (SB (SW 1092 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 21817 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21322 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23883 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 7170 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (SB (SW 462 3 1 0 0 [7,8,4])) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 7879 3 0 2 0 [4,8,7,9,2,0,1,3,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21320 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22967 3 1 0 2 [8,7,9,4,2,3,0,1,6,5]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 4734 0 1 2 0 [7,0,8,2,4,3,9,5])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 5548 0 1 3 0 [5,1,0,3,4,6,7,8])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (SB (SW 329 1 3 0 0 [0,4,7])) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10521 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 21818 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21379 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21321 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23748 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 10483 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11315 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (SB (SW 4726 1 3 2 0 [0,2,4,3,7,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10556 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10522 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 21820 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21329 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21325 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23891 1 0 2 3 [2,3,4,0,1,5,6,8,7,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10549 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10645 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 4)) (DF 1) (SB (SW 4198 0 1 3 0 [5,0,3,4,6,7,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 5477 3 0 2 0 [4,8,7,2,0,1,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 21821 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21327 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 4 1) (DN (SW 21323 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DN (SW 23167 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 4734 0 1 2 0 [7,0,8,2,4,3,9,5])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 10485 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10524 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 21822 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21382 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21380 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21328 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21324 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23820 3 1 0 2 [8,7,9,4,2,3,0,1,6,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 10486 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11317 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DG 4 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 4) (SB (SW 10556 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11335 0 1 2 0 [7,0,1,8,2,4,3,9,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4)) (SB (SW 6270 1 3 2 0 [2,4,3,8,7,9,6,5])) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10525 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 21823 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21332 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23818 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 472 3 2 0 0 [8,9,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 462 3 1 0 0 [7,8,3])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 7875 3 0 1 0 [6,9,7,8,4,1,0,5,3])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21330 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22968 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 4740 0 2 1 0 [7,1,9,4,5,8,2,3])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 792 3 2 0 0 [8,9,6,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 329 1 3 0 0 [0,3,7])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 10478 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl145_ok : checkNarSlice certNarTbl 21824 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21383 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21331 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23749 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 10479 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11238 3 0 1 0 [6,9,7,8,4,1,0,5,3,2])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10526 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 9702 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 10557 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (DF 3))
]
private theorem sl146_ok : checkNarSlice certNarTbl 21826 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (BP 3 (DG 6 1) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21339 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21335 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23829 2 1 0 3 [5,4,6,2,3,1,0,9,8,7])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10550 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 8042 1 0 2 0 [8,3,2,7,0,1,9,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))))))) (DF 3)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 473 3 2 0 0 [8,9,5])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 5475 3 0 1 0 [6,9,7,4,1,0,5,3])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl147_ok : checkNarSlice certNarTbl 21827 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (BP 3 (DG 3 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21337 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 3 1) (DN (SW 21333 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 3 1) (DN (SW 23168 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 4740 0 2 1 0 [7,1,9,4,5,8,2,3])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 356 3 2 0 0 [3,9,5])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 10481 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl148_ok : checkNarSlice certNarTbl 21828 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21386 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21384 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21338 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21334 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23821 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (SB (SW 10557 0 1 2 0 [7,0,1,8,2,3,9,4,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11249 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 10482 0 1 3 0 [4,1,0,5,2,3,6,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11293 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DG 3 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10528 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 9716 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 21829 sl149 = true := rfl

private def st_21830 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0],[0]] [] [] 7 7)]
private def d10 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1992 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 3 0 [0,2,5])) (DG 2 1)) (BP 3 (DN (SW 2218 0 3 1 0 [2,0,8,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 2 3 0 [1,2,7])) (DG 2 1)) (BP 3 (DN (SW 2218 0 1 2 0 [0,1,4,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2602 0 1 3 0 [0,2,3,5,8])) (DG 2 1)) (BP 3 (DN (SW 22025 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1))) (DG 1 1))) (DG 0 1))))
private theorem d10_ok : checkNarDesubTree certNarTbl st_21830 15 (A0.setS 0 0) d10 = true := rfl
private def d11 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1989 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 2 0 [3,4,6])) (DG 2 1)) (BP 3 (DN (SW 2081 1 0 2 0 [3,4,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 1 3 0 [0,2,5])) (DG 2 1)) (BP 3 (DN (SW 2227 1 2 0 0 [4,3,6,0])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 2 3 0 [1,2,7])) (DG 2 1)) (BP 3 (DN (SW 2216 0 1 2 0 [0,1,3,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 1 3 0 [0,2,3,5])) (DG 2 1)) (BP 3 (DN (SW 14866 1 3 2 0 [5,4,3,8,9,6,0,2,1])) (DG 2 1))) (DG 1 1))) (DG 0 1))))
private theorem d11_ok : checkNarDesubTree certNarTbl st_21830 15 (A0.setS 0 1) d11 = true := rfl
private def d9 : NarDesubTree := BS 0 d10 d11
private theorem d9_ok : checkNarDesubTree certNarTbl st_21830 15 A0 d9 = true := checkNarDesubTree_branchS_of rfl d10_ok d11_ok
private def t8 : NarTree := D d9
private theorem t8_ok : checkNarTree certNarTbl st_21830 15 t8 = true := checkNarTree_desub_of d9_ok
private def t7 : NarTree := FR 3 t8 (DF 2) (SB (SW 4392 1 0 2 0 [8,3,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 389 1 0 0 0 [8,3,2])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2)
private theorem t7_ok : checkNarTree certNarTbl st_21830 7 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private def t6 : NarTree := FR 2 t7 (DF 1) (SB (SW 3226 0 1 3 0 [6,1,0,2,4,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 296 0 3 0 0 [6,2,7])) (DG 2 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)
private theorem t6_ok : checkNarTree certNarTbl st_21830 3 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private def t5 : NarTree := FR 1 t6 (DF 0) (SB (SW 3205 2 0 3 0 [4,6,3,0,2,8])) (DF 0) (DF 0) (SB (SW 1862 3 2 0 0 [5,5,8,9,4,4,7])) (DF 0) (DF 0) (DF 0)
private theorem t5_ok : checkNarTree certNarTbl st_21830 1 t5 = true := checkNarTree_freeze_fast_of rfl t6_ok rfl
private def t4 : NarTree := FR 0 t5 (SB (SW 1090 1 3 0 0 [0,3,5,2,8])) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (SB (SW 3754 3 1 2 0 [2,8,9,0,5,1,7])) (DF 0) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)
private theorem t4_ok : checkNarTree certNarTbl st_21830 0 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private theorem st_21830_ok : ∃ st tr, certNarTbl.get 21830 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21830) (tr := t4) rfl (checkNarRoot_of rfl t4_ok)

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21641 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23744 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21391 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23740 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 10687 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10697 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10694 3 2 0 0 [5,8,9,4,7,6,3,2,1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 392 1 2 0 0 [0,4,6])) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (SB (SW 4938 1 2 3 0 [0,3,4,1,6,7,2,8])) (DF 0) (SB (SW 10683 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 21831 sl150 = true := rfl

private def st_21832 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[2,0],[]] [] [] 7 7),(NF [3,1,3] [[],[2,0]] [] [] 1 7),(NF [3,2,3] [[],[2,0]] [] [] 1 7)]
private def t15 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21648 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21425 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21428 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21407 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21416 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DN (SW 21395 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21404 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21424 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23787 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 688 1 2 0 0 [8,5,4,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5592 1 2 0 0 [8,5,4,9,7,6,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 10687 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2))
private theorem t15_ok : checkNarTree certNarTbl st_21832 7 t15 = true := rfl
private def t14 : NarTree := FR 0 t15 (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1336 1 3 0 0 [0,0,3,5,2,8])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,7,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2))) (DF 0) (SB (SW 10686 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0)
private theorem t14_ok : checkNarTree certNarTbl st_21832 6 t14 = true := checkNarTree_freeze_fast_of rfl t15_ok rfl
private def t13 : NarTree := FR 2 t14 (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10933 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1)
private theorem t13_ok : checkNarTree certNarTbl st_21832 2 t13 = true := checkNarTree_freeze_fast_of rfl t14_ok rfl
private def t12 : NarTree := FR 1 t13 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10719 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t12_ok : checkNarTree certNarTbl st_21832 0 t12 = true := checkNarTree_freeze_fast_of rfl t13_ok rfl
private theorem st_21832_ok : ∃ st tr, certNarTbl.get 21832 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21832) (tr := t12) rfl (checkNarRoot_of rfl t12_ok)

private def st_21833 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [2,3,2] [[2,0],[]] [] [] 7 7),(NF [3,0,3] [[0],[0]] [] [] 1 7),(NF [3,2,3] [[],[2,0]] [] [] 1 7)]
private def t19 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21649 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21620 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21639 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21408 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21417 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DN (SW 21396 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21405 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21602 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])) (DN (SW 19072 1 2 3 0 [4,5,3,7,9,8,0,1,2])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 688 2 1 0 0 [9,7,6,5])) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10591 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 10697 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2))
private theorem t19_ok : checkNarTree certNarTbl st_21833 7 t19 = true := rfl
private def t18 : NarTree := FR 0 t19 (DF 2) (SB (SW 10041 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [1,7,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2))) (DF 0) (SB (SW 10685 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0)
private theorem t18_ok : checkNarTree certNarTbl st_21833 6 t18 = true := checkNarTree_freeze_fast_of rfl t19_ok rfl
private def t17 : NarTree := FR 2 t18 (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10700 1 3 0 0 [6,4,5,3,7,9,8,0,2,1])) (DF 1) (DF 1) (DF 1)
private theorem t17_ok : checkNarTree certNarTbl st_21833 2 t17 = true := checkNarTree_freeze_fast_of rfl t18_ok rfl
private def t16 : NarTree := FR 1 t17 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10707 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0) (DF 0) (DF 0)
private theorem t16_ok : checkNarTree certNarTbl st_21833 0 t16 = true := checkNarTree_freeze_fast_of rfl t17_ok rfl
private theorem st_21833_ok : ∃ st tr, certNarTbl.get 21833 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21833) (tr := t16) rfl (checkNarRoot_of rfl t16_ok)

private def st_21834 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [2,3,2] [[2,0],[]] [] [] 7 7),(NF [3,0,3] [[0],[0]] [] [] 1 7),(NF [3,1,3] [[],[2,0]] [] [] 1 7),(NF [3,2,3] [[],[2,0]] [] [] 1 7)]
private def t23 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21650 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21409 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21418 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21409 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21418 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DN (SW 21397 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21406 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21406 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DN (SW 19077 1 2 0 3 [4,3,6,0,1,2,8,9,7])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 6903 2 1 0 0 [9,6,5,4,3,7,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 2 1 0 0 [9,6,5,8,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 10694 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2))
private theorem t23_ok : checkNarTree certNarTbl st_21834 7 t23 = true := rfl
private def t22 : NarTree := FR 0 t23 (DF 2) (SB (SW 6903 1 2 3 0 [0,3,4,5,6,2,8,9,7])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,5])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [1,7,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2))) (DF 0) (SB (SW 10694 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0)
private theorem t22_ok : checkNarTree certNarTbl st_21834 6 t22 = true := checkNarTree_freeze_fast_of rfl t23_ok rfl
private def t21 : NarTree := FR 2 t22 (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10710 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)
private theorem t21_ok : checkNarTree certNarTbl st_21834 2 t21 = true := checkNarTree_freeze_fast_of rfl t22_ok rfl
private def t20 : NarTree := FR 1 t21 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10710 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 0) (DF 0)
private theorem t20_ok : checkNarTree certNarTbl st_21834 0 t20 = true := checkNarTree_freeze_fast_of rfl t21_ok rfl
private theorem st_21834_ok : ∃ st tr, certNarTbl.get 21834 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21834) (tr := t20) rfl (checkNarRoot_of rfl t20_ok)

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21412 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21400 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23131 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 2 1 0 0 [9,6,5,8,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10711 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 6249 0 2 3 0 [0,1,2,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 5704 1 2 3 0 [0,3,4,1,6,2,8,7])) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 21835 sl151 = true := rfl

private def st_21836 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0,0],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[0,0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0,0]] [] [] 7 7),(NF [3,2,3] [[0],[0,0]] [] [] 7 7)]
private def t25 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 1992 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2011 0 2 3 0 [1,2,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2011 0 1 3 0 [0,2,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2011 0 1 3 0 [0,2,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 1989 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2081 1 0 2 0 [3,4,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2092 0 1 3 0 [0,2,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2092 0 2 3 0 [1,2,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2007 0 1 3 0 [0,2,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 389 1 0 0 0 [8,3,2])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))
private theorem t25_ok : checkNarTree certNarTbl st_21836 1 t25 = true := rfl
private def t24 : NarTree := FR 0 t25 (DF 2) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (SB (SW 5453 1 2 3 0 [0,4,5,1,7,2,8,9])) (DF 0) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)
private theorem t24_ok : checkNarTree certNarTbl st_21836 0 t24 = true := checkNarTree_freeze_fast_of rfl t25_ok rfl
private theorem st_21836_ok : ∃ st tr, certNarTbl.get 21836 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21836) (tr := t24) rfl (checkNarRoot_of rfl t24_ok)

private def st_21837 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0,0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0,0],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[0]] [] [] 7 7),(NF [3,2,3] [[0],[0,0]] [] [] 7 7)]
private def t29 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 1992 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2013 0 2 3 0 [1,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,5,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,5,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 1989 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2082 1 0 3 0 [3,5,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2082 1 0 3 0 [3,5,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2092 0 2 3 0 [1,2,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2007 0 1 3 0 [0,2,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 296 0 2 0 0 [8,1,9])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
private theorem t29_ok : checkNarTree certNarTbl st_21837 7 t29 = true := rfl
private def t28 : NarTree := FR 0 t29 (DF 2) (DF 8) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 418 2 1 0 0 [1,6,3])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (SB (SW 12 2 0 0 0 [1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)
private theorem t28_ok : checkNarTree certNarTbl st_21837 6 t28 = true := checkNarTree_freeze_fast_of rfl t29_ok rfl
private def t27 : NarTree := FR 2 t28 (DF 1) (DF 7) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1)
private theorem t27_ok : checkNarTree certNarTbl st_21837 2 t27 = true := checkNarTree_freeze_fast_of rfl t28_ok rfl
private def t26 : NarTree := FR 1 t27 (DF 0) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)
private theorem t26_ok : checkNarTree certNarTbl st_21837 0 t26 = true := checkNarTree_freeze_fast_of rfl t27_ok rfl
private theorem st_21837_ok : ∃ st tr, certNarTbl.get 21837 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21837) (tr := t26) rfl (checkNarRoot_of rfl t26_ok)

private def sl152 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 1992 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2013 0 2 3 0 [1,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2026 3 1 0 0 [8,7,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2013 0 2 3 0 [1,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 1989 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2091 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2007 0 2 3 0 [1,2,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2025 3 1 0 0 [8,7,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2025 3 1 0 0 [8,7,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 7) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 418 2 1 0 0 [1,5,3])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1862 2 1 0 0 [9,9,6,5,8,8,4])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl152_ok : checkNarSlice certNarTbl 21838 sl152 = true := rfl

private def st_21839 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[2,0],[2]] [] [] 7 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2],[2,0]] [] [] 1 7)]
private def t31 : NarTree := (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21645 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21642 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23782 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21413 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21401 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23772 1 2 3 0 [4,5,3,7,6,8,9,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 10687 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11264 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1337 1 3 0 0 [0,0,3,5,2,8])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,7,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 10691 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10934 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (DF 1))
private theorem t31_ok : checkNarTree certNarTbl st_21839 2 t31 = true := rfl
private def t30 : NarTree := FR 1 t31 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10721 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t30_ok : checkNarTree certNarTbl st_21839 0 t30 = true := checkNarTree_freeze_fast_of rfl t31_ok rfl
private theorem st_21839_ok : ∃ st tr, certNarTbl.get 21839 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21839) (tr := t30) rfl (checkNarRoot_of rfl t30_ok)

private def sl153 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21646 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21643 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23779 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21414 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21402 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23769 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 10697 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11271 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 8) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [1,7,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 10690 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10706 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10715 2 3 0 0 [4,6,7,5,9,8,3,1,2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 21840 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21647 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21644 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23786 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21415 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21403 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23784 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 10694 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11267 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 7) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,5])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 2 0 0 0 [1,7,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 10695 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 10712 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10717 2 3 0 0 [4,5,6,9,8,7,3,1,2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 21841 sl154 = true := rfl

private def st_21842 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[1],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[0,1],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0,1]] [] [] 7 7),(NF [3,2,3] [[0],[0,1]] [] [] 7 7)]
private def t33 : NarTree := (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 3 1 0 [2,0,8,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 1 2 0 [0,1,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22025 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 2 0 [3,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2227 1 2 0 0 [4,3,6,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 1 2 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14866 1 3 2 0 [5,4,3,8,9,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 1233 0 3 0 0 [6,6,1,2,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DN (SW 296 0 3 0 0 [6,2,7])) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1233 0 3 0 0 [3,3,0,2,5,8])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 389 2 0 0 0 [4,6,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 2 (DL 4) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
private theorem t33_ok : checkNarTree certNarTbl st_21842 1 t33 = true := rfl
private def t32 : NarTree := FR 0 t33 (SB (SW 1091 1 2 0 0 [0,3,4,1,6])) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)
private theorem t32_ok : checkNarTree certNarTbl st_21842 0 t32 = true := checkNarTree_freeze_fast_of rfl t33_ok rfl
private theorem st_21842_ok : ∃ st tr, certNarTbl.get 21842 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21842) (tr := t32) rfl (checkNarRoot_of rfl t32_ok)

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 2 1 0 [1,0,6,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2602 0 1 2 0 [0,1,3,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22025 1 2 3 0 [4,5,3,6,7,9,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2227 1 3 0 0 [5,3,8,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 1 2 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14866 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 779 3 0 0 0 [7,9,8,2])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (DG 0 0)) (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 389 1 0 0 0 [6,3,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (DL 6) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 4380 2 3 0 0 [4,6,7,8,3,1,0])) (DF 0) (DF 0) (SB (SW 1539 2 3 0 0 [4,4,6,7,5,9])) (DF 0) (DF 0) (DF 0)) (SB (SW 1090 1 2 0 0 [0,3,4,1,6])) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl155_ok : checkNarSlice certNarTbl 21843 sl155 = true := rfl

private def st_21844 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[1],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0,1],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[1]] [] [] 7 7),(NF [3,1,3] [[0],[0,1]] [] [] 7 7),(NF [3,2,3] [[0],[0,1]] [] [] 2 7)]
private def t35 : NarTree := (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 2 1 0 [1,0,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2602 0 1 2 0 [0,1,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22025 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 3 1 0 [2,0,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 1 2 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14866 3 2 1 0 [9,8,7,6,5,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 779 3 0 0 0 [6,9,7,2])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DN (SW 389 1 0 0 0 [5,3,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (DL 5) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4380 2 3 0 0 [4,5,6,7,3,1,0])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 296 0 2 0 0 [3,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 2 (DL 4) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
private theorem t35_ok : checkNarTree certNarTbl st_21844 1 t35 = true := rfl
private def t34 : NarTree := FR 0 t35 (SB (SW 1090 1 2 0 0 [0,3,4,1,5])) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)
private theorem t34_ok : checkNarTree certNarTbl st_21844 0 t34 = true := checkNarTree_freeze_fast_of rfl t35_ok rfl
private theorem st_21844_ok : ∃ st tr, certNarTbl.get 21844 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21844) (tr := t34) rfl (checkNarRoot_of rfl t34_ok)

private def st_21845 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[0],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0],[0]] [] [] 7 7)]
private def d42 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1992 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11465 1 2 0 3 [3,2,4,5])) (DG 4 1)) (BP 3 (DN (SW 2219 0 2 1 0 [1,0,2,3])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 1 2 0 [0,1,3,5])) (DG 6 1)) (BP 3 (DN (SW 2218 0 1 2 0 [0,1,3,5])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2220 0 1 3 0 [0,4,7,8])) (DG 7 0)) (BP 3 (DN (SW 22024 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0))) (DG 1 1))) (DG 0 1))))
private theorem d42_ok : checkNarDesubTree certNarTbl st_21845 15 (A0.setS 0 0) d42 = true := rfl
private def d43 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1989 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 2 0 [2,3,5])) (DG 4 1)) (BP 3 (DN (SW 2081 1 0 2 0 [2,3,5])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 3 0 [2,4,7])) (DG 4 1)) (BP 3 (DN (SW 2227 1 2 0 0 [3,2,5,0])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 2 0 3 0 [5,6,7])) (DG 6 1)) (BP 3 (DN (SW 2227 2 3 0 0 [6,5,7,1])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11492 1 2 0 3 [3,2,4,8,7])) (DG 7 0)) (BP 3 (DN (SW 22023 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0))) (DG 1 1))) (DG 0 1))))
private theorem d43_ok : checkNarDesubTree certNarTbl st_21845 15 (A0.setS 0 1) d43 = true := rfl
private def d41 : NarDesubTree := BS 0 d42 d43
private theorem d41_ok : checkNarDesubTree certNarTbl st_21845 15 A0 d41 = true := checkNarDesubTree_branchS_of rfl d42_ok d43_ok
private def t40 : NarTree := D d41
private theorem t40_ok : checkNarTree certNarTbl st_21845 15 t40 = true := checkNarTree_desub_of d41_ok
private def t39 : NarTree := FR 2 t40 (DF 1) (SB (SW 3205 3 0 1 0 [6,7,5,1,0,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 3 0) (DG 0 1)) (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 389 3 0 0 0 [6,7,1])) (DR 6))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)
private theorem t39_ok : checkNarTree certNarTbl st_21845 11 t39 = true := checkNarTree_freeze_fast_of rfl t40_ok rfl
private def t38 : NarTree := FR 0 t39 (SB (SW 1091 1 2 0 0 [0,2,3,1,5])) (SB (SW 918 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 418 1 2 0 0 [0,3,5])) (DG 4 1)) (BP 3 (DG 7 0) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 37 1 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 380 1 2 0 0 [0,3,1])) (DF 0)
private theorem t38_ok : checkNarTree certNarTbl st_21845 10 t38 = true := checkNarTree_freeze_fast_of rfl t39_ok rfl
private def t37 : NarTree := FR 3 t38 (DF 4) (SB (SW 3498 0 1 2 0 [7,0,1,8,2,4,6])) (DF 4) (DF 4) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 296 0 1 0 0 [7,0,8])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 322 1 0 0 0 [8,2,7])) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 7) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,7])) (DF 0) (DF 7) (DF 0))) (DF 4) (DF 7) (DF 4)
private theorem t37_ok : checkNarTree certNarTbl st_21845 2 t37 = true := checkNarTree_freeze_fast_of rfl t38_ok rfl
private def t36 : NarTree := FR 1 t37 (DF 0) (SB (SW 5424 0 2 3 0 [2,0,1,3,5,4,7,8])) (DF 0) (DF 0) (SB (SW 1862 3 2 0 0 [4,4,8,9,3,3,6])) (DF 0) (DF 0) (DF 0)
private theorem t36_ok : checkNarTree certNarTbl st_21845 0 t36 = true := checkNarTree_freeze_fast_of rfl t37_ok rfl
private theorem st_21845_ok : ∃ st tr, certNarTbl.get 21845 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21845) (tr := t36) rfl (checkNarRoot_of rfl t36_ok)

private def st_21846 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0,0],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[0,0],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0,0]] [] [] 7 7),(NF [3,2,3] [[0],[0,0]] [] [] 7 7)]
private def t47 : NarTree := (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 1992 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2013 0 2 3 0 [1,6,7])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,4,7])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,4,7])) (DG 7 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 1989 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2081 1 0 2 0 [2,3,5])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2025 3 2 0 0 [9,7,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2025 3 1 0 0 [8,7,2])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2025 3 1 0 0 [8,7,2])) (DG 7 0))) (DG 1 1))) (DG 0 1)))))) (DF 7) (DF 7) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 418 1 2 0 0 [0,3,5])) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (SB (SW 380 1 2 0 0 [0,3,1])) (DF 0))
private theorem t47_ok : checkNarTree certNarTbl st_21846 14 t47 = true := rfl
private def t46 : NarTree := FR 3 t47 (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 296 0 1 0 0 [7,0,8])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 322 1 0 0 0 [8,2,7])) (DG 1 1))) (DG 0 1)))))) (DF 7) (DF 7) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,7])) (DF 0) (DF 7) (DF 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)
private theorem t46_ok : checkNarTree certNarTbl st_21846 6 t46 = true := checkNarTree_freeze_fast_of rfl t47_ok rfl
private def t45 : NarTree := FR 2 t46 (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)
private theorem t45_ok : checkNarTree certNarTbl st_21846 2 t45 = true := checkNarTree_freeze_fast_of rfl t46_ok rfl
private def t44 : NarTree := FR 1 t45 (DF 0) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)
private theorem t44_ok : checkNarTree certNarTbl st_21846 0 t44 = true := checkNarTree_freeze_fast_of rfl t45_ok rfl
private theorem st_21846_ok : ∃ st tr, certNarTbl.get 21846 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21846) (tr := t44) rfl (checkNarRoot_of rfl t44_ok)

private def st_21847 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[0,1],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[1]] [] [] 7 7),(NF [3,1,3] [[0],[0,1]] [] [] 2 7),(NF [3,2,3] [[0],[0,1]] [] [] 7 7)]
private def t50 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2219 0 2 1 0 [1,0,2,3])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 1 2 0 [0,1,3,5])) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22024 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 2 0 [2,3,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2227 1 2 0 0 [3,2,5,0])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2227 2 3 0 0 [6,5,7,1])) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 22023 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 6760 3 1 0 0 [6,9,8,7,3,2,5,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 3 0) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DN (SW 389 3 0 0 0 [6,7,1])) (DR 6)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 5808 2 3 0 0 [3,6,5,4,8,7,1,0])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 1 0)) (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 389 2 0 0 0 [3,5,0])) (DR 4)) (DL 4)) (DG 1 1)))) (BP 0 (BS 2 (DL 3) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
private theorem t50_ok : checkNarTree certNarTbl st_21847 9 t50 = true := rfl
private def t49 : NarTree := FR 0 t50 (SB (SW 1091 1 2 0 0 [0,2,3,1,5])) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0)
private theorem t49_ok : checkNarTree certNarTbl st_21847 8 t49 = true := checkNarTree_freeze_fast_of rfl t50_ok rfl
private def t48 : NarTree := FR 3 t49 (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)
private theorem t48_ok : checkNarTree certNarTbl st_21847 0 t48 = true := checkNarTree_freeze_fast_of rfl t49_ok rfl
private theorem st_21847_ok : ∃ st tr, certNarTbl.get 21847 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21847) (tr := t48) rfl (checkNarRoot_of rfl t48_ok)

private def sl156 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21651 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23743 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21420 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23739 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (SB (SW 392 1 2 0 0 [0,3,5])) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7997 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (SB (SW 10684 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10688 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10686 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10685 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 21848 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21652 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21653 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23781 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21427 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21423 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23771 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (DF 7) (DF 7) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4251 1 2 3 0 [0,2,3,4,1,8,9])) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (SB (SW 10692 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0)) (DF 4) (SB (SW 10686 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DF 4) (DF 4) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11277 2 0 1 0 [9,6,5,7,1,0,8,3,2,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7))) (DF 7) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10935 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10722 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 21849 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21417 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DG 2 1)) (BP 3 (DN (SW 21405 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19072 2 1 3 0 [6,7,5,4,9,8,1,0,2])) (DG 2 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10641 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 792 2 0 0 0 [7,5,1,2])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 5705 2 0 3 0 [3,6,5,7,1,0,2,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 10567 3 1 0 0 [7,9,8,6,4,3,5,2,0,1])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 4961 2 1 3 0 [1,5,6,7,0,3,2,9])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 3106 3 1 2 0 [2,8,0,3,7,5])) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 21850 sl158 = true := rfl

private def st_21851 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,3,2] [[0],[0]] [] [] 1 7),(NF [3,1,3] [[],[2,0]] [] [] 1 7),(NF [3,2,3] [[0],[0]] [] [] 1 7)]
private def d57 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21698 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21618 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21681 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21508 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21511 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1))))
private theorem d57_ok : checkNarDesubTree certNarTbl st_21851 15 (A0.setS 0 0) d57 = true := rfl
private def d58 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21607 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1)) (BP 3 (DN (SW 21485 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 7 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21499 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 7 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21484 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21498 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DN (SW 21467 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21479 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21480 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DN (SW 21592 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21507 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 23493 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 21600 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DN (SW 19415 1 0 3 2 [3,5,4,0,2,1,8,6,7])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 2601 0 1 3 0 [0,2,3,5,8])))))) (DG 0 1))))
private theorem d58_ok : checkNarDesubTree certNarTbl st_21851 15 (A0.setS 0 1) d58 = true := rfl
private def d56 : NarDesubTree := BS 0 d57 d58
private theorem d56_ok : checkNarDesubTree certNarTbl st_21851 15 A0 d56 = true := checkNarDesubTree_branchS_of rfl d57_ok d58_ok
private def t55 : NarTree := D d56
private theorem t55_ok : checkNarTree certNarTbl st_21851 15 t55 = true := checkNarTree_desub_of d56_ok
private def t54 : NarTree := FR 3 t55 (DF 2) (SB (SW 6904 1 2 0 0 [8,5,4,3,9,7,6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 7998 1 2 0 0 [8,5,4,9,7,6,0,1,2])) (DG 7 0))) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 10700 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2)
private theorem t54_ok : checkNarTree certNarTbl st_21851 7 t54 = true := checkNarTree_freeze_fast_of rfl t55_ok rfl
private def t53 : NarTree := FR 2 t54 (DF 1) (SB (SW 4612 0 1 3 0 [1,0,2,3,4,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 1091 0 3 0 0 [6,1,2,7,9])) (DR 7))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [6,2])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2))) (DF 1) (SB (SW 10933 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1)
private theorem t53_ok : checkNarTree certNarTbl st_21851 3 t53 = true := checkNarTree_freeze_fast_of rfl t54_ok rfl
private def t52 : NarTree := FR 1 t53 (DF 0) (SB (SW 756 0 2 0 0 [3,0,1,4])) (DF 0) (DF 0) (SB (SW 10936 0 3 2 0 [3,0,2,1,5,8,9,4,6,7])) (DF 0) (DF 0) (DF 0)
private theorem t52_ok : checkNarTree certNarTbl st_21851 1 t52 = true := checkNarTree_freeze_fast_of rfl t53_ok rfl
private def t51 : NarTree := FR 0 t52 (DF 1) (SB (SW 10042 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0) (DF 0) (SB (SW 1862 2 3 0 0 [1,1,6,7,2,2,9])) (DF 0) (SB (SW 10699 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0)
private theorem t51_ok : checkNarTree certNarTbl st_21851 0 t51 = true := checkNarTree_freeze_fast_of rfl t52_ok rfl
private theorem st_21851_ok : ∃ st tr, certNarTbl.get 21851 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21851) (tr := t51) rfl (checkNarRoot_of rfl t51_ok)

private def st_21852 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[0]] [] [] 1 7),(NF [3,0,3] [[0],[0]] [] [] 1 7),(NF [3,1,3] [[],[2,0]] [] [] 1 7),(NF [3,2,3] [[0],[0]] [] [] 1 7)]
private def d65 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21699 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21609 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21622 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 21488 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21502 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1))))
private theorem d65_ok : checkNarDesubTree certNarTbl st_21852 15 (A0.setS 0 0) d65 = true := rfl
private def d66 : NarDesubTree := (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21608 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (BP 3 (DN (SW 21487 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21501 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21486 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21500 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DN (SW 21468 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 21481 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21482 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DN (SW 21593 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21483 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DN (SW 21606 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 21594 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DN (SW 19416 1 0 2 3 [3,4,0,1,2,5,6,8,7])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DN (SW 2601 0 1 2 0 [0,1,3,4,5])))))) (DG 0 1))))
private theorem d66_ok : checkNarDesubTree certNarTbl st_21852 15 (A0.setS 0 1) d66 = true := rfl
private def d64 : NarDesubTree := BS 0 d65 d66
private theorem d64_ok : checkNarDesubTree certNarTbl st_21852 15 A0 d64 = true := checkNarDesubTree_branchS_of rfl d65_ok d66_ok
private def t63 : NarTree := D d64
private theorem t63_ok : checkNarTree certNarTbl st_21852 15 t63 = true := checkNarTree_desub_of d64_ok
private def t62 : NarTree := FR 2 t63 (DF 1) (SB (SW 4612 0 1 3 0 [1,0,2,3,4,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 5593 1 0 3 0 [5,4,3,1,2,6,8,7])) (DR 6))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 10710 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)
private theorem t62_ok : checkNarTree certNarTbl st_21852 11 t62 = true := checkNarTree_freeze_fast_of rfl t63_ok rfl
private def t61 : NarTree := FR 3 t62 (DF 2) (SB (SW 10051 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1091 0 2 0 0 [7,2,1,9,6])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 2 0)))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [6,1])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1))) (DF 2) (SB (SW 10719 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2)
private theorem t61_ok : checkNarTree certNarTbl st_21852 3 t61 = true := checkNarTree_freeze_fast_of rfl t62_ok rfl
private def t60 : NarTree := FR 1 t61 (DF 0) (SB (SW 756 0 2 0 0 [3,0,1,4])) (DF 0) (DF 0) (SB (SW 10938 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t60_ok : checkNarTree certNarTbl st_21852 1 t60 = true := checkNarTree_freeze_fast_of rfl t61_ok rfl
private def t59 : NarTree := FR 0 t60 (DF 1) (SB (SW 10044 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0) (DF 0) (SB (SW 1862 3 2 0 0 [2,2,7,9,1,1,6])) (DF 0) (SB (SW 10707 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0)
private theorem t59_ok : checkNarTree certNarTbl st_21852 0 t59 = true := checkNarTree_freeze_fast_of rfl t60_ok rfl
private theorem st_21852_ok : ∃ st tr, certNarTbl.get 21852 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21852) (tr := t59) rfl (checkNarRoot_of rfl t59_ok)

private def st_21853 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t70 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21688 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)) (BP 3 (DN (SW 21670 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21680 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21662 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23276 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21610 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21549 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21567 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21493 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21474 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21543 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23190 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23858 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 10700 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11274 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2))
private theorem t70_ok : checkNarTree certNarTbl st_21853 7 t70 = true := rfl
private def t69 : NarTree := FR 2 t70 (DF 1) (DF 9) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 7695 0 3 1 0 [6,1,2,7,9,8,3,5,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [6,2])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 10934 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1)
private theorem t69_ok : checkNarTree certNarTbl st_21853 3 t69 = true := checkNarTree_freeze_fast_of rfl t70_ok rfl
private def t68 : NarTree := FR 0 t69 (DF 1) (SB (SW 10043 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1337 1 3 0 0 [0,0,3,5,2,8])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (SB (SW 201 2 0 0 0 [1,1,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 53 3 0 0 0 [1,7])) (DF 1))) (DF 0) (SB (SW 10704 1 2 3 0 [0,3,4,5,1,6,7,2,8,9])) (DF 0)
private theorem t68_ok : checkNarTree certNarTbl st_21853 2 t68 = true := checkNarTree_freeze_fast_of rfl t69_ok rfl
private def t67 : NarTree := FR 1 t68 (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10942 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t67_ok : checkNarTree certNarTbl st_21853 0 t67 = true := checkNarTree_freeze_fast_of rfl t68_ok rfl
private theorem st_21853_ok : ∃ st tr, certNarTbl.get 21853 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21853) (tr := t67) rfl (checkNarRoot_of rfl t67_ok)

private def st_21854 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t74 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21687 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)) (BP 3 (DN (SW 21669 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21631 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 21578 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21581 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21611 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21548 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21566 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21494 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21475 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21542 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21577 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23942 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 10933 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11403 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2))
private theorem t74_ok : checkNarTree certNarTbl st_21854 7 t74 = true := rfl
private def t73 : NarTree := FR 2 t74 (DF 1) (DF 9) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 4523 3 0 1 0 [7,9,8,1,6,5,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 858 1 0 0 0 [6,5,7,2,1])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 10706 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DF 1)
private theorem t73_ok : checkNarTree certNarTbl st_21854 3 t73 = true := checkNarTree_freeze_fast_of rfl t74_ok rfl
private def t72 : NarTree := FR 0 t73 (DF 1) (DF 8) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 740 2 3 0 0 [1,2,9,8])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (SB (SW 201 2 0 0 0 [1,1,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 53 3 0 0 0 [1,8])) (DF 1))) (DF 0) (SB (SW 10703 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0)
private theorem t72_ok : checkNarTree certNarTbl st_21854 2 t72 = true := checkNarTree_freeze_fast_of rfl t73_ok rfl
private def t71 : NarTree := FR 1 t72 (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10937 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)
private theorem t71_ok : checkNarTree certNarTbl st_21854 0 t71 = true := checkNarTree_freeze_fast_of rfl t72_ok rfl
private theorem st_21854_ok : ∃ st tr, certNarTbl.get 21854 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21854) (tr := t71) rfl (checkNarRoot_of rfl t71_ok)

private def st_21855 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t78 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21690 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)) (BP 3 (DN (SW 21672 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21635 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 21588 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21591 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21612 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21551 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21569 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21495 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21476 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21545 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21587 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23856 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 5594 1 0 3 0 [5,4,3,1,2,6,8,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 10712 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1))
private theorem t78_ok : checkNarTree certNarTbl st_21855 11 t78 = true := rfl
private def t77 : NarTree := FR 3 t78 (DF 2) (SB (SW 10719 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11295 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 6) (DF 1))) (DF 2) (DF 2) (DF 2)
private theorem t77_ok : checkNarTree certNarTbl st_21855 3 t77 = true := checkNarTree_freeze_fast_of rfl t78_ok rfl
private def t76 : NarTree := FR 0 t77 (DF 1) (DF 7) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 740 2 3 0 0 [1,2,9,7])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 53 3 0 0 0 [1,8])) (DF 1)) (DF 2) (SB (SW 201 2 0 0 0 [1,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 10709 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0)
private theorem t76_ok : checkNarTree certNarTbl st_21855 2 t76 = true := checkNarTree_freeze_fast_of rfl t77_ok rfl
private def t75 : NarTree := FR 1 t76 (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 10943 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t75_ok : checkNarTree certNarTbl st_21855 0 t75 = true := checkNarTree_freeze_fast_of rfl t76_ok rfl
private theorem st_21855_ok : ∃ st tr, certNarTbl.get 21855 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21855) (tr := t75) rfl (checkNarRoot_of rfl t75_ok)

private def st_21856 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t82 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21689 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1)) (BP 3 (DN (SW 21671 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21615 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1)) (BP 3 (DN (SW 21553 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21571 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21613 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21550 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21568 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21496 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21477 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21544 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21547 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 23860 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 10710 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11283 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2))
private theorem t82_ok : checkNarTree certNarTbl st_21856 7 t82 = true := rfl
private def t81 : NarTree := FR 2 t82 (DF 1) (DF 9) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 4683 1 0 3 0 [6,3,4,5,0,1,2,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [5,2])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 10721 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1)
private theorem t81_ok : checkNarTree certNarTbl st_21856 3 t81 = true := checkNarTree_freeze_fast_of rfl t82_ok rfl
private def t80 : NarTree := FR 0 t81 (DF 1) (SB (SW 10045 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1337 1 3 0 0 [0,0,3,4,2,8])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (SB (SW 201 2 0 0 0 [1,1,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 53 3 0 0 0 [1,7])) (DF 1))) (DF 0) (SB (SW 10715 1 3 2 0 [0,3,4,2,8,9,1,6,7,5])) (DF 0)
private theorem t80_ok : checkNarTree certNarTbl st_21856 2 t80 = true := checkNarTree_freeze_fast_of rfl t81_ok rfl
private def t79 : NarTree := FR 1 t80 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10944 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t79_ok : checkNarTree certNarTbl st_21856 0 t79 = true := checkNarTree_freeze_fast_of rfl t80_ok rfl
private theorem st_21856_ok : ∃ st tr, certNarTbl.get 21856 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21856) (tr := t79) rfl (checkNarRoot_of rfl t79_ok)

private def st_21857 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t86 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21691 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1)) (BP 3 (DN (SW 21673 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21623 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1)) (BP 3 (DN (SW 21621 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21640 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21614 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21552 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (BS 3 (DG 9 1) (BP 3 (DN (SW 21570 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21497 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21478 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 9 1) (BP 3 (DN (SW 21546 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21605 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19147 3 1 2 0 [8,9,7,4,3,5,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DN (SW 4365 0 1 3 0 [5,6,3,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 10717 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DF 1))
private theorem t86_ok : checkNarTree certNarTbl st_21857 11 t86 = true := rfl
private def t85 : NarTree := FR 3 t86 (DF 2) (SB (SW 10707 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11280 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 9) (DF 1) (DF 9) (DF 1))) (DF 2) (DF 2) (DF 2)
private theorem t85_ok : checkNarTree certNarTbl st_21857 3 t85 = true := checkNarTree_freeze_fast_of rfl t86_ok rfl
private def t84 : NarTree := FR 0 t85 (DF 1) (DF 7) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 740 2 3 0 0 [1,2,9,7])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 91 1 0 0 0 [0,6,3])) (DR 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 53 3 0 0 0 [1,7])) (DF 1))) (DF 0) (SB (SW 10722 1 2 3 0 [0,3,4,1,6,5,2,8,9,7])) (DF 0)
private theorem t84_ok : checkNarTree certNarTbl st_21857 2 t84 = true := checkNarTree_freeze_fast_of rfl t85_ok rfl
private def t83 : NarTree := FR 1 t84 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10951 2 0 3 0 [3,6,5,1,0,2,4,9,7,8])) (DF 0) (DF 0) (DF 0)
private theorem t83_ok : checkNarTree certNarTbl st_21857 0 t83 = true := checkNarTree_freeze_fast_of rfl t84_ok rfl
private theorem st_21857_ok : ∃ st tr, certNarTbl.get 21857 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21857) (tr := t83) rfl (checkNarRoot_of rfl t83_ok)

private def st_21858 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,3,2] [[],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[]] [] [] 7 7),(NF [3,1,3] [[2],[2]] [] [] 7 7),(NF [3,2,3] [[2,0],[]] [] [] 7 7)]
private def t90 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21700 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21616 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 21637 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21616 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 21637 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (BP 2 (BS 3 (BP 3 (DN (SW 21503 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 21596 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 21596 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 4 0)) (BS 3 (BP 3 (DN (SW 19070 1 3 0 2 [4,2,3,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)))) (DG 0 1)))))) (DF 1) (SB (SW 688 3 1 0 0 [6,9,8,3])) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4358 0 1 3 0 [5,1,0,3,6,7,9])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 10688 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1))
private theorem t90_ok : checkNarTree certNarTbl st_21858 11 t90 = true := rfl
private def t89 : NarTree := FR 0 t90 (DF 1) (SB (SW 688 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 4358 2 3 1 0 [1,5,6,7,0,3,2])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 247 1 3 0 0 [0,2,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 1))) (DF 0) (SB (SW 10688 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0)
private theorem t89_ok : checkNarTree certNarTbl st_21858 10 t89 = true := checkNarTree_freeze_fast_of rfl t90_ok rfl
private def t88 : NarTree := FR 3 t89 (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10699 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)
private theorem t88_ok : checkNarTree certNarTbl st_21858 2 t88 = true := checkNarTree_freeze_fast_of rfl t89_ok rfl
private def t87 : NarTree := FR 1 t88 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10699 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 0)
private theorem t87_ok : checkNarTree certNarTbl st_21858 0 t87 = true := checkNarTree_freeze_fast_of rfl t88_ok rfl
private theorem st_21858_ok : ∃ st tr, certNarTbl.get 21858 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21858) (tr := t87) rfl (checkNarRoot_of rfl t87_ok)

private def st_21859 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t94 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21701 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21702 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21683 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21682 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23273 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21619 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21617 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21638 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21510 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21506 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21599 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23183 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 23855 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 740 0 3 0 0 [5,6,7,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 10935 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1))
private theorem t94_ok : checkNarTree certNarTbl st_21859 11 t94 = true := rfl
private def t93 : NarTree := FR 0 t94 (DF 1) (DF 7) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4365 2 1 3 0 [1,0,2,4,9,8,7])) (DG 4 1))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DG 5 0) (DG 3 1)) (BP 3 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0)))) (DF 1))) (DF 0) (SB (SW 10705 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0)
private theorem t93_ok : checkNarTree certNarTbl st_21859 10 t93 = true := checkNarTree_freeze_fast_of rfl t94_ok rfl
private def t92 : NarTree := FR 3 t93 (DF 4) (SB (SW 10699 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11273 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 6) (DF 1)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0))) (DF 4) (DF 4) (DF 4)
private theorem t92_ok : checkNarTree certNarTbl st_21859 2 t92 = true := checkNarTree_freeze_fast_of rfl t93_ok rfl
private def t91 : NarTree := FR 1 t92 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10946 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t91_ok : checkNarTree certNarTbl st_21859 0 t91 = true := checkNarTree_freeze_fast_of rfl t92_ok rfl
private theorem st_21859_ok : ∃ st tr, certNarTbl.get 21859 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21859) (tr := t91) rfl (checkNarRoot_of rfl t91_ok)

private def st_21860 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[2,0],[0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t97 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21684 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21664 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21663 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21660 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23854 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21626 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21561 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21560 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21539 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23852 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 10706 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11276 1 0 2 0 [8,5,3,4,0,2,1,9,6,7])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10934 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11385 3 1 0 0 [7,9,8,5,4,3,6,2,0,1])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t97_ok : checkNarTree certNarTbl st_21860 3 t97 = true := rfl
private def t96 : NarTree := FR 0 t97 (DF 1) (DF 6) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,6,7,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (SB (SW 53 2 0 0 0 [1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 53 3 0 0 0 [1,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 10713 1 3 2 0 [0,3,5,4,2,8,9,1,7,6])) (DF 0)
private theorem t96_ok : checkNarTree certNarTbl st_21860 2 t96 = true := checkNarTree_freeze_fast_of rfl t97_ok rfl
private def t95 : NarTree := FR 1 t96 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10955 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t95_ok : checkNarTree certNarTbl st_21860 0 t95 = true := checkNarTree_freeze_fast_of rfl t96_ok rfl
private theorem st_21860_ok : ∃ st tr, certNarTbl.get 21860 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21860) (tr := t95) rfl (checkNarRoot_of rfl t95_ok)

private def st_21861 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[2]] [] [] 7 7),(NF [2,1,2] [[2],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t100 : NarTree := (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21685 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21666 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21665 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21661 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23850 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21627 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21563 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21562 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21540 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23840 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 10712 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11282 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 10721 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11368 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2))
private theorem t100_ok : checkNarTree certNarTbl st_21861 3 t100 = true := rfl
private def t99 : NarTree := FR 0 t100 (DF 1) (DF 7) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 3 2 0 0 [2,7,9,1])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (SB (SW 53 3 0 0 0 [1,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 53 2 0 0 0 [1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 10716 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0)
private theorem t99_ok : checkNarTree certNarTbl st_21861 2 t99 = true := checkNarTree_freeze_fast_of rfl t100_ok rfl
private def t98 : NarTree := FR 1 t99 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10956 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t98_ok : checkNarTree certNarTbl st_21861 0 t98 = true := checkNarTree_freeze_fast_of rfl t99_ok rfl
private theorem st_21861_ok : ∃ st tr, certNarTbl.get 21861 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21861) (tr := t98) rfl (checkNarRoot_of rfl t98_ok)

private def st_21862 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,2,1] [[2,0],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[2,0],[0]] [] [] 1 7),(NF [2,1,2] [[2],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7)]
private def t103 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21686 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21667 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21668 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21659 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23848 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21628 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21565 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21564 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21541 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23838 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 10717 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11289 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 10715 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11286 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t103_ok : checkNarTree certNarTbl st_21862 3 t103 = true := rfl
private def t102 : NarTree := FR 0 t103 (DF 1) (DF 5) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,5,7,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (DL 1) (BP 3 (DN (SW 91 1 0 0 0 [0,4,2])) (DR 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 53 2 0 0 0 [1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 10723 1 2 3 0 [0,3,4,1,6,5,7,2,9,8])) (DF 0)
private theorem t102_ok : checkNarTree certNarTbl st_21862 2 t102 = true := checkNarTree_freeze_fast_of rfl t103_ok rfl
private def t101 : NarTree := FR 1 t102 (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 11201 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0) (DF 0) (DF 0)
private theorem t101_ok : checkNarTree certNarTbl st_21862 0 t101 = true := checkNarTree_freeze_fast_of rfl t102_ok rfl
private theorem st_21862_ok : ∃ st tr, certNarTbl.get 21862 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21862) (tr := t101) rfl (checkNarRoot_of rfl t101_ok)

private def sl159 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21692 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21674 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23778 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21629 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21573 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23768 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 10688 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11359 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 3277 2 3 1 0 [1,5,6,0,3,2])) (DG 4 1)) (DG 4 0)) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 247 1 3 0 0 [0,2,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 10693 1 3 2 0 [0,2,4,3,8,7,9,1,6,5])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10703 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10704 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 21863 sl159 = true := rfl

private def st_21864 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[2,0],[0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t107 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21693 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21696 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21676 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21675 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23846 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21632 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21630 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21580 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21576 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23836 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 10935 0 1 3 0 [5,1,0,2,3,4,6,7,8,9])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11384 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DG 4 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1))
private theorem t107_ok : checkNarTree certNarTbl st_21864 11 t107 = true := rfl
private def t106 : NarTree := FR 0 t107 (DF 1) (DF 5) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DN (SW 4529 2 1 3 0 [1,0,2,4,9,8,7])) (DG 4 1))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DG 5 0) (DG 3 1)) (BP 3 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 10714 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0)
private theorem t106_ok : checkNarTree certNarTbl st_21864 10 t106 = true := checkNarTree_freeze_fast_of rfl t107_ok rfl
private def t105 : NarTree := FR 3 t106 (DF 4) (SB (SW 10703 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11364 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0))) (DF 4) (DF 4) (DF 4)
private theorem t105_ok : checkNarTree certNarTbl st_21864 2 t105 = true := checkNarTree_freeze_fast_of rfl t106_ok rfl
private def t104 : NarTree := FR 1 t105 (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10958 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t104_ok : checkNarTree certNarTbl st_21864 0 t104 = true := checkNarTree_freeze_fast_of rfl t105_ok rfl
private theorem st_21864_ok : ∃ st tr, certNarTbl.get 21864 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21864) (tr := t104) rfl (checkNarRoot_of rfl t104_ok)

private def sl160 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 2083 3 0 2 0 [7,9,4])) (DG 3 1)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 2249 1 0 3 0 [2,3,0,7])) (DG 3 1)) (BP 3 (DN (SW 2026 2 3 0 0 [6,4,7])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 2026 2 1 0 0 [5,4,2])) (DG 6 1)) (BP 3 (DN (SW 2026 2 1 0 0 [5,4,2])) (DG 6 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (BP 2 (BS 3 (BP 3 (DN (SW 1991 0 1 3 0 [0,3,7])) (DG 3 1)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 3 0 [2,3,7])) (DG 3 1)) (BP 3 (DN (SW 2025 2 3 0 0 [6,4,7])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 2025 2 1 0 0 [5,4,2])) (DG 6 1)) (BP 3 (DN (SW 2025 2 1 0 0 [5,4,2])) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 418 1 3 0 0 [0,3,7])) (DG 3 1)) (BP 3 (DG 7 0) (DG 3 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (SB (SW 511 3 2 0 0 [7,9,4])) (DF 0)) (DF 0) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 1) (SB (SW 1862 3 1 0 0 [6,6,9,8,5,5,3])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl160_ok : checkNarSlice certNarTbl 21865 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21694 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21677 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23780 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21633 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21583 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23770 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 10887 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (SB (SW 10698 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0)) (DF 1) (SB (SW 10685 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11263 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10705 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 10709 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3))
]
private theorem sl161_ok : checkNarSlice certNarTbl 21866 sl161 = true := rfl

private def st_21867 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[2,0],[0]] [] [] 1 7),(NF [2,1,2] [[2],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t110 : NarTree := (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21695 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21697 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21679 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21678 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23849 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21636 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21634 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21590 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21586 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23839 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 3 1)) (BP 3 (DN (SW 4529 2 1 3 0 [1,0,2,3,9,8,7])) (DG 3 1))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (SB (SW 10718 1 3 2 0 [0,2,3,8,7,9,1,5,6,4])) (DF 0)) (DF 3) (SB (SW 10709 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11279 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1)) (DL 9)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7))) (DF 1) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0))) (DF 3) (DF 3) (DF 3))
private theorem t110_ok : checkNarTree certNarTbl st_21867 6 t110 = true := rfl
private def t109 : NarTree := FR 2 t110 (DF 1) (SB (SW 10722 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DF 1) (DF 1) (TR (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11296 1 0 3 0 [5,2,3,4,0,1,6,8,7,9])) (DG 3 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)
private theorem t109_ok : checkNarTree certNarTbl st_21867 2 t109 = true := checkNarTree_freeze_fast_of rfl t110_ok rfl
private def t108 : NarTree := FR 1 t109 (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10959 0 2 3 0 [2,0,1,4,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)
private theorem t108_ok : checkNarTree certNarTbl st_21867 0 t108 = true := checkNarTree_freeze_fast_of rfl t109_ok rfl
private theorem st_21867_ok : ∃ st tr, certNarTbl.get 21867 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21867) (tr := t108) rfl (checkNarRoot_of rfl t108_ok)

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 3 1 0 [2,0,8,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22025 1 3 2 0 [5,4,3,8,9,7,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2227 1 2 0 0 [4,3,6,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14866 1 3 2 0 [5,4,3,8,9,6,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1233 0 3 0 0 [3,3,0,2,5,8])) (DF 0) (DF 0) (SB (SW 1131 3 2 0 0 [5,8,9,4,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 777 2 3 0 0 [1,6,7,2])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 21868 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 2 1 0 [1,0,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22025 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 3 1 0 [2,0,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14866 3 2 1 0 [9,8,7,6,5,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (SB (SW 1233 0 2 0 0 [3,3,0,1,4,5])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 296 0 2 0 0 [3,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (SB (SW 777 3 2 0 0 [2,7,9,1])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 21869 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2602 0 2 1 0 [1,0,5,6,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22025 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 2 1 0 [1,0,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14866 2 1 3 0 [6,7,5,3,4,8,1,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (SB (SW 779 2 0 0 0 [3,6,5,1])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 389 2 0 0 0 [3,5,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 777 2 3 0 0 [1,5,7,2])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 21870 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11465 1 2 0 3 [3,2,4,5])) (DG 4 1)) (BP 3 (DN (SW 2219 0 2 1 0 [1,0,2,3])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2220 0 1 3 0 [0,4,7,8])) (DG 7 0)) (BP 3 (DN (SW 22024 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 3 0 [2,4,7])) (DG 4 1)) (BP 3 (DN (SW 2227 1 2 0 0 [3,2,5,0])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11492 1 2 0 3 [3,2,4,8,7])) (DG 7 0)) (BP 3 (DN (SW 22023 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 4) (SB (SW 779 2 0 0 0 [9,6,5,1])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 296 0 1 0 0 [7,0,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 322 1 0 0 0 [8,2,7])) (DG 1 1)) (DG 1 0)) (DG 0 1))))))) (DF 4) (DF 7) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 5728 1 3 2 0 [0,2,4,3,8,7,1,6])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 0) (SB (SW 4896 2 3 0 0 [3,6,5,4,8,7,1,0])) (DF 0) (DF 0) (SB (SW 1539 3 2 0 0 [4,4,8,9,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 21871 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2013 0 2 3 0 [1,6,7])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,4,7])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2025 3 2 0 0 [9,7,5])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 2025 3 1 0 0 [8,7,2])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 296 0 1 0 0 [7,0,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 322 1 0 0 0 [8,2,7])) (DG 1 1)) (DG 1 0)) (DG 0 1))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 21872 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2219 0 2 1 0 [1,0,2,3])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22024 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2227 1 2 0 0 [3,2,5,0])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22023 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 5732 1 2 3 0 [0,2,3,4,1,6,8,7])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (SB (SW 4908 2 3 0 0 [3,6,5,4,8,7,1,0])) (DF 0) (DF 0) (SB (SW 1131 3 2 0 0 [4,8,9,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 21873 sl167 = true := rfl

private def st_21874 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[1],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[1]] [] [] 7 7),(NF [2,1,2] [[0],[0,1]] [] [] 2 7),(NF [2,3,2] [[0],[0,1]] [] [] 7 7),(NF [3,0,3] [[2,0],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0,1],[0]] [] [] 7 7)]
private def t113 : NarTree := (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 2 1 0 [1,0,5,2])) (DG 3 1)) (BP 3 (DN (SW 2218 0 2 1 0 [1,0,5,2])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2220 0 1 3 0 [0,3,7,8])) (DG 7 0)) (BP 3 (DN (SW 22024 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 3 0 [2,3,7])) (DG 3 1)) (BP 3 (DN (SW 2227 1 3 0 0 [3,2,7,0])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11492 2 1 0 3 [5,4,6,9,7])) (DG 7 0)) (BP 3 (DN (SW 22023 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (SB (SW 8305 3 2 0 0 [3,8,9,7,5,4,2,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DL 3) (BP 3 (DN (SW 389 3 0 0 0 [3,7,0])) (DR 3))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 779 2 0 0 0 [9,6,4,1])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 296 0 1 0 0 [7,0,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 322 1 0 0 0 [8,2,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))) (DF 3) (DF 7) (DF 3))
private theorem t113_ok : checkNarTree certNarTbl st_21874 5 t113 = true := rfl
private def t112 : NarTree := FR 0 t113 (SB (SW 5745 1 3 2 0 [0,3,8,7,9,1,5,4])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)
private theorem t112_ok : checkNarTree certNarTbl st_21874 4 t112 = true := checkNarTree_freeze_fast_of rfl t113_ok rfl
private def t111 : NarTree := FR 2 t112 (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)
private theorem t111_ok : checkNarTree certNarTbl st_21874 0 t111 = true := checkNarTree_freeze_fast_of rfl t112_ok rfl
private theorem st_21874_ok : ∃ st tr, certNarTbl.get 21874 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21874) (tr := t111) rfl (checkNarRoot_of rfl t111_ok)

private def sl168 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 2013 0 2 3 0 [1,6,7])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,3,7])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 2025 3 2 0 0 [9,7,4])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DN (SW 2025 3 1 0 0 [8,7,2])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 296 0 1 0 0 [7,0,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DN (SW 322 1 0 0 0 [8,2,7])) (DG 1 1)) (DG 1 0)) (DG 0 1))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl168_ok : checkNarSlice certNarTbl 21875 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 2 1 0 [1,0,5,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22024 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 7 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2227 1 3 0 0 [3,2,7,0])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 22023 3 2 1 0 [9,8,7,6,5,4,3,2,1,0])) (DG 7 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (SB (SW 8445 0 2 3 0 [2,0,1,4,5,3,7,9,8])) (DF 0) (DF 0) (SB (SW 2272 0 3 2 0 [2,3,7,9,4])) (DF 0) (DF 0) (DF 0)) (SB (SW 5747 1 3 2 0 [0,3,8,7,9,1,5,4])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl169_ok : checkNarSlice certNarTbl 21876 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22318 0 3 2 1 [2,1,0,8,9,7,6,3,5,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22213 0 2 3 1 [1,2,0,7,6,8,9,3,4,5]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (SB (SW 4626 0 1 2 0 [2,0,1,3,5,4,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 2465 3 1 0 0 [7,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1074 0 3 0 0 [3,0,2,5,8])) (DF 0) (DF 0) (SB (SW 3472 0 3 2 0 [3,0,2,1,5,8,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 2465 2 1 3 0 [1,0,5,9,8])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 21877 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22317 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 22211 0 2 3 1 [1,2,0,5,7,6,8,9,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (SB (SW 2465 0 1 2 0 [8,9,3,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 7997 2 3 0 0 [3,6,7,5,4,9,8,1,0])) (DF 0) (DF 0) (SB (SW 3474 3 2 0 0 [4,9,3,7,6,1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 5597 0 1 3 0 [5,1,0,6,3,4,7,9])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 2465 3 1 2 0 [2,0,3,7,5])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 21878 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21416 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21404 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23787 1 2 0 3 [4,3,5,6,7,0,1,2,8,9])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10634 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 792 1 0 0 0 [5,3,0,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 5480 3 1 0 0 [7,9,8,4,3,6,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 4349 2 0 3 0 [4,6,7,3,0,2,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 7975 3 1 2 0 [2,8,0,5,3,4,1,7,6])) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 21879 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21418 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21406 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19077 1 2 0 3 [4,3,6,0,1,2,8,9,7])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10639 2 1 0 0 [9,6,5,8,4,3,7,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 730 1 0 0 0 [8,3,7,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 6239 3 1 0 0 [9,8,7,4,3,2,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 4350 2 3 0 0 [4,6,8,7,3,2,0])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 2777 1 2 3 0 [0,3,4,2,8,9])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 4141 3 1 2 0 [2,7,8,0,3,4,1])) (DF 0))
]
private theorem sl173_ok : checkNarSlice certNarTbl 21880 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21410 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21398 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23147 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5592 1 2 0 0 [8,5,4,9,7,6,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 8711 0 1 3 0 [6,1,0,2,3,4,5,8,9])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10720 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 8102 3 1 2 0 [2,8,0,5,3,4,1,7,6])) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 21881 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21411 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21399 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23227 3 2 0 1 [9,8,7,6,2,1,0,5,4,3])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10591 2 1 0 0 [9,7,6,4,5,3,8,1,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 8100 3 0 1 0 [7,9,8,1,0,6,5,3,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 5589 3 2 0 0 [5,9,8,4,7,6,3,0])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 8098 3 2 1 0 [2,8,9,1,7,0,5,4,3])) (DF 0))
]
private theorem sl175_ok : checkNarSlice certNarTbl 21882 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21421 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23756 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 7890 3 1 0 0 [6,9,8,7,4,3,2,5,1])) (DF 1) (DF 1) (DF 1)) (DF 7) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 3172 1 3 2 0 [0,2,4,3,7,1])) (DF 0)) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 7888 3 2 0 0 [4,8,9,7,3,6,5,2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 21883 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21419 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 22954 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (SB (SW 688 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1336 1 0 0 0 [8,8,4,2,7,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 8041 3 1 0 0 [6,9,8,7,4,3,2,5,1])) (DF 1) (DF 1) (DF 1)) (DF 7) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 5702 1 3 2 0 [0,2,4,3,8,7,1,6])) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10644 3 2 0 0 [4,8,9,7,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 21884 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DG 7 0) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 7 0) (DG 4 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21428 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21424 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23787 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10633 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10638 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 7735 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 7) (SB (SW 688 1 2 0 0 [0,2,3,5])) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 4604 3 1 2 0 [7,8,9,4,2,3,5])) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 3009 3 0 2 0 [4,8,7,2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl178_ok : checkNarSlice certNarTbl 21885 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21426 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 4 1) (DN (SW 21422 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DN (SW 23129 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1336 1 0 0 0 [8,8,4,2,7,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 7990 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 10689 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 8146 2 0 3 0 [3,5,6,2,1,0,4,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl179_ok : checkNarSlice certNarTbl 21886 sl179 = true := rfl

private def st_21887 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0,0]] [] [] 7 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0],[0,0]] [] [] 7 7),(NF [3,1,3] [[0],[2,0]] [] [] 7 7),(NF [3,2,3] [[0,0],[0]] [] [] 7 7)]
private def t116 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (BP 3 (DG 7 1) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21498 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21479 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21592 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23493 2 0 3 1 [6,7,1,2,0,9,8,4,3,5])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19415 1 0 3 2 [3,5,4,0,2,1,8,6,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 1 3 0 [0,2,3,5,8])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10649 1 2 0 0 [8,5,4,3,9,7,6,0,1,2])) (DN (SW 730 1 2 0 0 [8,4,9,7])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 0 0 0 [5,3,0,2])) (DN (SW 792 1 0 0 0 [5,3,0,2])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 5774 0 1 3 0 [6,1,0,2,3,4,7,8])) (DF 1) (DF 1) (DF 7) (DF 1) (SB (SW 5480 3 1 0 0 [7,9,8,4,3,6,2,1])) (DF 1))
private theorem t116_ok : checkNarTree certNarTbl st_21887 3 t116 = true := rfl
private def t115 : NarTree := FR 1 t116 (DF 0) (SB (SW 756 0 2 0 0 [3,0,1,4])) (DF 0) (DF 0) (SB (SW 4142 3 2 0 0 [5,8,9,4,3,2,0])) (DF 0) (DF 0) (DF 0)
private theorem t115_ok : checkNarTree certNarTbl st_21887 1 t115 = true := checkNarTree_freeze_fast_of rfl t116_ok rfl
private def t114 : NarTree := FR 0 t115 (DF 1) (SB (SW 924 1 3 0 0 [0,3,5,2,8])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 8141 1 2 3 0 [0,3,4,5,1,6,7,8,9])) (DF 0)
private theorem t114_ok : checkNarTree certNarTbl st_21887 0 t114 = true := checkNarTree_freeze_fast_of rfl t115_ok rfl
private theorem st_21887_ok : ∃ st tr, certNarTbl.get 21887 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21887) (tr := t114) rfl (checkNarRoot_of rfl t114_ok)

private def st_21888 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0,0]] [] [] 7 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[0]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 7 7),(NF [2,3,2] [[0],[0,0]] [] [] 7 7),(NF [3,0,3] [[0,0],[0]] [] [] 1 7),(NF [3,2,3] [[0,0],[0]] [] [] 7 7)]
private def t119 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (BP 3 (DG 7 1) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21499 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21480 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21592 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21600 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19415 1 0 2 3 [3,4,5,0,1,2,6,8,9])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 1 2 0 [0,1,3,4,6])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10931 0 1 2 0 [8,2,0,1,3,5,4,9,6,7])) (DN (SW 792 1 2 0 0 [5,4,6,7])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 0 0 0 [5,3,0,2])) (DN (SW 792 1 0 0 0 [5,3,0,2])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 6907 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DF 1) (DF 1) (DF 7) (DF 1) (SB (SW 5705 1 0 3 0 [6,4,3,5,0,1,2,9])) (DF 1))
private theorem t119_ok : checkNarTree certNarTbl st_21888 3 t119 = true := rfl
private def t118 : NarTree := FR 1 t119 (DF 0) (SB (SW 756 0 2 0 0 [3,0,1,4])) (DF 0) (DF 0) (SB (SW 10922 3 0 2 0 [5,8,9,3,2,0,1,4,7,6])) (DF 0) (DF 0) (DF 0)
private theorem t118_ok : checkNarTree certNarTbl st_21888 1 t118 = true := checkNarTree_freeze_fast_of rfl t119_ok rfl
private def t117 : NarTree := FR 0 t118 (DF 1) (SB (SW 6905 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 4344 1 2 3 0 [0,3,4,5,1,7,8])) (DF 0)
private theorem t117_ok : checkNarTree certNarTbl st_21888 0 t117 = true := checkNarTree_freeze_fast_of rfl t118_ok rfl
private theorem st_21888_ok : ∃ st tr, certNarTbl.get 21888 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21888) (tr := t117) rfl (checkNarRoot_of rfl t117_ok)

private def st_21889 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0,0]] [] [] 7 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 7 7),(NF [2,3,2] [[0],[0,0]] [] [] 7 7),(NF [3,0,3] [[0,0],[0]] [] [] 1 7),(NF [3,1,3] [[0],[2,0]] [] [] 7 7),(NF [3,2,3] [[0,0],[0]] [] [] 7 7)]
private def t122 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (BP 3 (DG 6 1) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21500 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21481 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21593 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21606 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19416 1 0 2 3 [3,4,0,1,2,5,6,8,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 1 2 0 [0,1,3,4,5])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10669 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DN (SW 730 1 2 0 0 [8,4,9,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 730 1 0 0 0 [8,3,7,2])) (DN (SW 730 1 0 0 0 [8,3,7,2])))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 689 0 1 0 0 [7,2,8,3])))) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 4962 1 0 3 0 [5,4,3,0,1,2,6,8])) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 6239 3 1 0 0 [9,8,7,4,3,2,0,1])) (DF 1))
private theorem t122_ok : checkNarTree certNarTbl st_21889 3 t122 = true := rfl
private def t121 : NarTree := FR 1 t122 (DF 0) (SB (SW 756 0 2 0 0 [3,0,1,4])) (DF 0) (DF 0) (SB (SW 4488 0 2 3 0 [3,0,1,2,4,6,8])) (DF 0) (DF 0) (DF 0)
private theorem t121_ok : checkNarTree certNarTbl st_21889 1 t121 = true := checkNarTree_freeze_fast_of rfl t122_ok rfl
private def t120 : NarTree := FR 0 t121 (DF 1) (SB (SW 6909 1 2 3 0 [0,3,4,1,5,6,2,8,9])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 5478 3 1 2 0 [2,7,8,0,3,4,1,6])) (DF 0)
private theorem t120_ok : checkNarTree certNarTbl st_21889 0 t120 = true := checkNarTree_freeze_fast_of rfl t121_ok rfl
private theorem st_21889_ok : ∃ st tr, certNarTbl.get 21889 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21889) (tr := t120) rfl (checkNarRoot_of rfl t120_ok)

private def st_21890 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0,0]] [] [] 7 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 7 7),(NF [2,3,2] [[0],[0,0]] [] [] 7 7),(NF [3,1,3] [[0],[2,0]] [] [] 7 7),(NF [3,2,3] [[0,0],[0]] [] [] 7 7)]
private def t125 : NarTree := (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (BP 3 (DG 7 1) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21501 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21482 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 7 0) (BP 3 (DN (SW 21593 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21594 2 1 0 3 [6,5,7,3,4,1,0,2,9,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19416 1 0 3 2 [3,4,0,2,1,8,9,6,5])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 1 3 0 [0,2,3,4,8])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10656 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DN (SW 5646 1 0 2 0 [8,3,2,1,9,6,5,7])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 0 0 0 [4,3,0,2])) (DN (SW 792 1 0 0 0 [4,3,0,2])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 0) (SB (SW 3228 0 2 3 0 [3,0,1,2,6,8])) (DF 0) (DF 0) (SB (SW 4490 0 2 3 0 [3,0,1,2,6,7,8])) (DF 0) (DF 0) (DF 0))
private theorem t125_ok : checkNarTree certNarTbl st_21890 5 t125 = true := rfl
private def t124 : NarTree := FR 2 t125 (DF 1) (SB (SW 6931 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DF 1) (DF 1) (DF 7) (DF 1) (SB (SW 4349 1 0 3 0 [6,3,4,5,1,2,9])) (DF 1)
private theorem t124_ok : checkNarTree certNarTbl st_21890 1 t124 = true := checkNarTree_freeze_fast_of rfl t125_ok rfl
private def t123 : NarTree := FR 0 t124 (DF 1) (SB (SW 924 1 3 0 0 [0,3,4,2,8])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 10567 3 1 2 0 [2,8,9,0,4,3,1,7,6,5])) (DF 0)
private theorem t123_ok : checkNarTree certNarTbl st_21890 0 t123 = true := checkNarTree_freeze_fast_of rfl t124_ok rfl
private theorem st_21890_ok : ∃ st tr, certNarTbl.get 21890 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21890) (tr := t123) rfl (checkNarRoot_of rfl t123_ok)

private def st_21891 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0,0]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 7 7),(NF [3,0,3] [[0,0],[0]] [] [] 1 7),(NF [3,1,3] [[0],[2,0]] [] [] 7 7),(NF [3,2,3] [[0,0],[0]] [] [] 7 7)]
private def t128 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DG 9 0) (DG 2 1))) (BS 3 (DG 9 1) (BP 3 (DG 9 0) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21502 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21483 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 3 (DG 9 1) (BP 3 (DN (SW 21594 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21606 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19416 1 3 2 0 [4,3,8,9,7,6,5,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 3 1 2 0 [8,9,4,3,6])) (DG 2 1))))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10654 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])) (DN (SW 10664 1 2 0 0 [8,4,3,9,6,5,7,0,1,2])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 4303 1 2 0 0 [8,3,9,5,7,0,2])) (DN (SW 4309 1 2 0 0 [8,3,9,5,7,0,2])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 1) (SB (SW 4596 3 1 0 0 [9,8,7,4,3,0,1])) (DF 1) (DF 1) (DF 9) (DF 1) (SB (SW 4350 1 3 0 0 [6,4,9,7,5,2,1])) (DF 1))
private theorem t128_ok : checkNarTree certNarTbl st_21891 3 t128 = true := rfl
private def t127 : NarTree := FR 1 t128 (DF 0) (SB (SW 757 2 3 0 0 [3,4,9,8])) (DF 0) (DF 0) (SB (SW 5484 3 2 0 0 [4,8,9,7,3,6,2,0])) (DF 0) (DF 0) (DF 0)
private theorem t127_ok : checkNarTree certNarTbl st_21891 1 t127 = true := checkNarTree_freeze_fast_of rfl t128_ok rfl
private def t126 : NarTree := FR 0 t127 (DF 1) (SB (SW 6932 1 2 3 0 [0,3,4,1,5,2,8,9,7])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 3009 3 2 1 0 [2,7,9,1,5,0])) (DF 0)
private theorem t126_ok : checkNarTree certNarTbl st_21891 0 t126 = true := checkNarTree_freeze_fast_of rfl t127_ok rfl
private theorem st_21891_ok : ∃ st tr, certNarTbl.get 21891 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21891) (tr := t126) rfl (checkNarRoot_of rfl t126_ok)

private def sl180 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (BP 3 (DG 2 1) (DG 7 1))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21489 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21469 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21522 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22694 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17389 3 1 2 0 [8,9,5,4,3,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 7998 1 2 0 0 [8,5,4,9,7,6,0,1,2])) (DG 7 0))) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 7) (DF 1) (SB (SW 8711 0 1 3 0 [6,1,0,2,3,4,5,8,9])) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10939 0 2 3 0 [3,0,1,2,4,6,7,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 6908 1 2 3 0 [0,3,4,5,1,6,7,2,9])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 5589 3 1 2 0 [2,8,9,0,5,3,1,6])) (DF 0))
]
private theorem sl180_ok : checkNarSlice certNarTbl 21892 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (BP 3 (DG 2 1) (DG 7 1))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21490 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21470 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21521 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21532 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 18524 3 0 2 1 [8,9,2,1,0,7,5,3,4])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))) (DG 0 1)))))) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1091 0 2 0 0 [8,2,1,9,7])) (DG 7 0))) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 7) (DF 1) (SB (SW 8100 3 0 1 0 [7,9,8,1,0,6,5,3,4])) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 5980 0 2 3 0 [3,0,1,2,6,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 10701 1 2 3 0 [0,3,4,5,1,6,7,2,9,8])) (DF 0))
]
private theorem sl181_ok : checkNarSlice certNarTbl 21893 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (BP 3 (DG 2 1) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 14345 0 1 2 3 [0,1,2,3,4,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21471 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21524 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21538 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17387 3 1 0 2 [8,7,9,3,4,2,0,1,6])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))))) (DG 0 1)))))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 1091 0 2 0 0 [7,2,1,9,6])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 10711 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 10940 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 10708 1 2 3 0 [0,3,4,1,5,6,2,8,9,7])) (DF 0))
]
private theorem sl182_ok : checkNarSlice certNarTbl 21894 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (BP 3 (DG 2 1) (DG 7 1))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21491 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21472 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21523 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21526 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17394 3 1 2 0 [8,9,4,3,6,5,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 6 0) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 5593 1 0 2 0 [8,4,3,2,1,9,6,5])) (DG 7 0))) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10941 0 2 3 0 [3,0,1,2,5,6,7,4,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 7) (DF 1) (SB (SW 10720 1 0 3 0 [6,3,4,5,0,1,2,7,8,9])) (DF 1)) (DF 1) (SB (SW 4965 1 3 2 0 [0,3,4,2,9,1,6,5])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 5589 3 1 2 0 [2,8,9,0,4,3,1,5])) (DF 0))
]
private theorem sl183_ok : checkNarSlice certNarTbl 21895 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 9 0)) (BP 3 (DG 2 1) (DG 9 0))) (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DG 9 0)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 21492 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 2 1) (DN (SW 21473 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DN (SW 21525 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 21604 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23223 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 9) (DF 1) (SB (SW 6249 0 1 3 0 [1,0,2,3,4,7,8,9])) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10952 2 0 3 0 [3,6,5,1,0,2,4,9,7,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 1862 0 2 0 0 [7,7,2,1,9,9,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 8146 1 2 3 0 [0,3,4,1,6,5,2,9,7])) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 21896 sl184 = true := rfl

private def st_21897 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0],[0,0]] [] [] 7 7),(NF [3,0,3] [[0,0],[0]] [] [] 1 7),(NF [3,1,3] [[0],[2,0]] [] [] 7 7),(NF [3,2,3] [[0,0],[0]] [] [] 7 7)]
private def t131 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DG 7 0) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 7 0) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (BP 3 (DG 6 1) (DG 4 1))) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 4 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 21511 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21507 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 21600 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23493 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 19415 1 3 0 2 [4,2,3,8,7,9,0,6,5])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 2601 3 1 0 0 [8,7,4,2,0])) (DG 6 1))))) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10648 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DN (SW 730 1 2 0 0 [8,3,9,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10653 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DN (SW 730 1 2 0 0 [8,3,9,6])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (SB (SW 4596 3 1 0 0 [9,8,7,4,3,0,1])) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 7735 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1))
private theorem t131_ok : checkNarTree certNarTbl st_21897 3 t131 = true := rfl
private def t130 : NarTree := FR 0 t131 (DF 1) (SB (SW 6906 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 4344 1 2 3 0 [0,2,3,4,1,6,7])) (DF 0)
private theorem t130_ok : checkNarTree certNarTbl st_21897 2 t130 = true := checkNarTree_freeze_fast_of rfl t131_ok rfl
private def t129 : NarTree := FR 1 t130 (DF 0) (SB (SW 756 0 2 0 0 [2,0,1,3])) (DF 0) (DF 0) (SB (SW 5481 3 2 0 0 [4,8,9,7,3,6,2,0])) (DF 0) (DF 0) (DF 0)
private theorem t129_ok : checkNarTree certNarTbl st_21897 0 t129 = true := checkNarTree_freeze_fast_of rfl t130_ok rfl
private theorem st_21897_ok : ∃ st tr, certNarTbl.get 21897 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21897) (tr := t129) rfl (checkNarRoot_of rfl t129_ok)

private def sl185 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (BP 3 (DG 4 1) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21509 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 4 1) (DN (SW 21505 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 21598 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DN (SW 22689 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])))) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 23222 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 4 1))))) (DG 0 1)))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 6) (DF 1) (SB (SW 7990 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 10702 1 2 3 0 [0,2,3,4,1,5,6,8,9,7])) (DF 0)) (SB (SW 1862 2 0 0 0 [9,9,6,5,7,7,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10945 0 2 3 0 [2,0,1,3,5,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl185_ok : checkNarSlice certNarTbl 21898 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21592 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19415 1 0 3 2 [3,5,4,0,2,1,8,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 1 3 0 [0,2,3,5,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 730 1 2 0 0 [8,4,9,7])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 0 0 0 [5,3,0,2])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 792 1 3 0 0 [4,5,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 792 1 0 0 0 [4,3,0,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 0) (SB (SW 772 3 2 0 0 [5,8,9,4])) (DF 0) (DF 0) (SB (SW 704 3 2 0 0 [5,8,9,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 924 1 3 0 0 [0,3,5,2,8])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 704 2 3 0 0 [1,6,7,9])) (DF 0))
]
private theorem sl186_ok : checkNarSlice certNarTbl 21899 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21593 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19416 1 0 2 3 [3,4,0,1,2,5,6,8,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 0 1 2 0 [0,1,3,4,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 5646 1 0 3 0 [5,3,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 792 1 0 0 0 [4,3,0,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 730 1 2 0 0 [8,4,9,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 730 1 0 0 0 [8,3,7,2])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 689 0 1 0 0 [7,2,8,3])) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 2)) (DF 0) (SB (SW 3237 0 2 3 0 [3,0,1,2,5,8])) (DF 0) (DF 0) (SB (SW 704 2 3 0 0 [4,5,6,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 924 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 704 3 2 0 0 [2,7,9,6])) (DF 0))
]
private theorem sl187_ok : checkNarSlice certNarTbl 21900 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21594 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19416 1 2 3 0 [3,4,6,7,5,9,8,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 2 1 3 0 [6,7,3,4,9])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 8) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 792 1 2 0 0 [4,3,6,7])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 2 0 0 [4,3,6,7])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10664 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 4309 1 3 0 0 [6,4,7,8,5,0,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 1)) (DF 0) (SB (SW 772 2 3 0 0 [3,6,7,4])) (DF 0) (DF 0) (SB (SW 705 2 3 0 0 [3,6,7,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1120 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 2169 2 3 1 0 [1,5,7,0])) (DF 0))
]
private theorem sl188_ok : checkNarSlice certNarTbl 21901 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21522 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17389 3 1 2 0 [8,9,5,4,3,6,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 786 3 1 0 0 [9,8,5,4])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 786 3 1 0 0 [9,8,5,4])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 10923 2 0 3 0 [4,6,7,3,1,0,2,5,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 4963 1 2 3 0 [0,3,4,5,1,7,2,9])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 337 2 3 0 0 [1,6,7])) (DF 0))
]
private theorem sl189_ok : checkNarSlice certNarTbl 21902 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21521 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 18524 3 0 2 1 [8,9,2,1,0,7,5,3,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,5,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 473 3 0 0 0 [9,8,1])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 7973 2 1 3 0 [1,6,7,0,4,3,5,2,9])) (DF 0))
]
private theorem sl190_ok : checkNarSlice certNarTbl 21903 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21524 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17387 3 1 0 2 [8,7,9,3,4,2,0,1,6])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 2 1) (DN (SW 718 3 1 0 0 [6,9,8,5])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [4,5,6])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 7974 2 1 3 0 [1,5,6,0,4,3,2,9,8])) (DF 0))
]
private theorem sl191_ok : checkNarSlice certNarTbl 21904 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21523 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17394 3 1 2 0 [8,9,4,3,6,5,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,4,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,4,9])))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 0 1))))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 355 3 2 0 0 [4,9,6])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 3751 1 3 2 0 [0,3,4,2,9,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 337 2 3 0 0 [1,5,7])) (DF 0))
]
private theorem sl192_ok : checkNarSlice certNarTbl 21905 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21526 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17394 3 1 0 2 [9,8,4,3,0,1,7,6,5])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 10658 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 707 3 0 0 0 [7,8,5,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [3,6,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 337 2 3 0 0 [1,5,7])) (DF 0))
]
private theorem sl193_ok : checkNarSlice certNarTbl 21906 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DG 9 0))) (DG 1 1)) (BP 2 (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DN (SW 21525 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23223 3 1 2 0 [8,9,7,4,3,6,5,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DG 9 0)) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [6,4,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 355 3 2 0 0 [4,9,6])) (DF 0) (DF 0) (DF 0)) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 355 3 2 0 0 [2,9,5])) (DF 0))
]
private theorem sl194_ok : checkNarSlice certNarTbl 21907 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21567 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21543 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23858 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10932 0 1 3 0 [6,1,0,2,3,4,5,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 792 1 0 0 0 [4,3,0,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 5705 1 0 2 0 [8,5,3,4,0,2,1,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 707 2 3 0 0 [4,7,5,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 2778 1 2 3 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 5566 2 3 1 0 [1,6,7,2,0,4,5,3])) (DF 0))
]
private theorem sl195_ok : checkNarSlice certNarTbl 21908 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21566 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21542 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23942 1 3 0 2 [5,3,4,8,9,0,2,1,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10652 1 0 3 0 [6,4,3,5,0,1,2,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 0 0 0 [7,8,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 5480 2 1 0 0 [9,7,6,5,3,8,1,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 4492 0 2 3 0 [3,0,1,2,6,7,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 707 2 3 0 0 [1,7,2,8])) (DF 0))
]
private theorem sl196_ok : checkNarSlice certNarTbl 21909 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21569 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21545 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23856 3 1 0 2 [8,7,9,3,4,2,0,1,6,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 8 0) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 10657 1 0 3 0 [5,4,3,0,1,2,6,8,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 0 0 0 [6,7,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 8) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [5,6,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 4349 1 0 2 0 [8,3,4,7,2,1,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 707 2 3 0 0 [1,6,2,7])) (DF 0))
]
private theorem sl197_ok : checkNarSlice certNarTbl 21910 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21568 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21544 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23860 3 1 2 0 [8,9,4,3,7,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 8080 1 0 3 0 [6,3,4,5,1,2,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 730 1 0 0 0 [6,3,5,1])) (DG 2 1))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 6239 2 1 0 0 [7,6,5,4,3,1,0,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 2310 1 2 3 0 [0,3,1,6,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 5479 2 1 3 0 [1,5,6,0,3,4,2,9])) (DF 0))
]
private theorem sl198_ok : checkNarSlice certNarTbl 21911 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21571 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21547 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23860 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 8047 1 3 0 0 [6,3,4,7,9,8,5,2,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 0 0 0 [7,8,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 2) (SB (SW 4350 1 2 0 0 [9,3,7,5,8,1,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [6,7,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 473 2 3 0 0 [5,7,8])) (DF 0))
]
private theorem sl199_ok : checkNarSlice certNarTbl 21912 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 9 1) (BP 3 (DN (SW 21570 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 9 1) (BP 3 (DN (SW 21546 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19147 3 1 2 0 [8,9,7,4,3,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DN (SW 10660 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 1129 0 3 0 0 [5,1,2,7,9])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 776 3 2 0 0 [4,8,9,6])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10567 2 1 0 0 [9,6,5,8,3,4,7,1,0,2])) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 776 3 2 0 0 [2,7,9,5])) (DF 0))
]
private theorem sl200_ok : checkNarSlice certNarTbl 21913 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21597 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23892 1 3 0 2 [4,2,3,8,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 12051 1 3 2 0 [4,3,2,9,7,6,5])) (DG 6 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5703 3 1 0 0 [6,9,8,4,3,2,5,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 792 1 0 0 0 [3,2,0,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 1) (SB (SW 2773 1 3 2 0 [0,2,4,7,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 471 3 2 0 0 [7,9,5])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (SB (SW 999 3 0 0 0 [4,4,8,7,2])) (DF 0) (DF 0) (SB (SW 10391 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl201_ok : checkNarSlice certNarTbl 21914 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21595 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 23005 3 1 2 0 [8,9,7,4,3,2,6,5,0,1]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 10384 3 1 0 0 [6,9,8,7,4,3,2,5,0,1]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 472 3 0 0 0 [9,7,1]))) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 1) (SB (SW 2525 2 3 1 0 [1,6,7,8,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 786 2 3 0 0 [5,6,9,7])) (DF 0)) (SB (SW 6905 1 0 2 0 [8,4,2,3,7,0,1,9,5])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 8044 3 0 2 0 [4,8,7,9,2,0,1,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl202_ok : checkNarSlice certNarTbl 21915 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21637 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21596 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 19070 1 3 0 2 [4,2,3,7,9,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10635 3 1 0 0 [6,9,8,7,4,3,2,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 792 1 0 0 0 [3,2,0,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 1) (SB (SW 688 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 3106 2 1 3 0 [1,5,0,4,9,7])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 4344 1 0 2 0 [8,4,2,3,7,1,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 8141 3 0 2 0 [4,8,7,9,2,0,1,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl203_ok : checkNarSlice certNarTbl 21916 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21600 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 19415 1 3 0 2 [4,2,3,8,7,9,0,6,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 2601 3 1 0 0 [8,7,4,2,0])) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 792 1 3 0 0 [3,4,8,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 792 1 0 0 0 [3,2,0,1])) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (FR 2 (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 730 1 2 0 0 [8,3,9,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 730 1 2 0 0 [8,3,9,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 4)) (DF 1) (SB (SW 3750 1 2 3 0 [0,2,3,4,1,6,8])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 704 2 3 0 0 [1,5,6,9])) (DF 0)) (DF 0) (SB (SW 757 0 3 0 0 [2,4,7,8])) (DF 0) (DF 0) (SB (SW 704 3 2 0 0 [4,8,9,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl204_ok : checkNarSlice certNarTbl 21917 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 21598 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 23222 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 4 1) (DN (SW 786 3 1 0 0 [9,8,4,3])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 4 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 337 2 3 0 0 [1,5,6])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10924 2 0 3 0 [3,5,6,2,1,0,4,9,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl205_ok : checkNarSlice certNarTbl 21918 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21638 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21599 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 23855 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 8710 0 1 3 0 [5,1,0,3,4,6,7,8,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 356 3 0 0 0 [6,7,1])) (DG 4 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 1)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 473 2 3 0 0 [5,6,7])) (DF 0)) (DF 4) (SB (SW 4344 1 0 2 0 [8,4,2,3,7,1,6])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 707 2 3 0 0 [3,6,4,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl206_ok : checkNarSlice certNarTbl 21919 sl206 = true := rfl

private def sl207 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21603 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23895 1 3 0 2 [3,2,8,7,9,0,1,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23099 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])) (DG 6 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1002 1 3 0 0 [5,5,3,6,9])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 730 1 0 0 0 [5,2,4,1])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DN (SW 689 0 1 0 0 [4,1,5,2])) (DR 6)) (DG 3 0)) (DG 0 1))))))) (DF 1)) (DF 0) (SB (SW 999 3 0 0 0 [3,3,8,7,2])) (DF 0) (DF 0) (SB (SW 471 3 2 0 0 [8,9,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 2773 1 3 2 0 [0,2,3,7,1,6])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 471 3 2 0 0 [7,9,4])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl207_ok : checkNarSlice certNarTbl 21920 sl207 = true := rfl

private def sl208 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21601 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 23006 3 1 0 2 [8,7,9,3,2,0,1,6,5,4]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 992 3 1 0 0 [6,9,5,5,3]))) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 3 1) (DN (SW 472 3 0 0 0 [9,7,1]))) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 0 1))))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 373 3 2 0 0 [3,9,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 2525 2 3 1 0 [1,6,7,8,2])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 786 2 3 0 0 [4,6,9,7])) (DF 0)) (SB (SW 6909 1 0 2 0 [8,3,2,7,0,1,9,5,4])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl208_ok : checkNarSlice certNarTbl 21921 sl208 = true := rfl

private def sl209 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21639 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21602 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 19072 3 1 0 2 [8,7,9,2,0,1,6,5,4])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 10632 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 730 1 0 0 0 [5,2,4,1])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 0 1))))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 4344 3 0 2 0 [3,8,7,9,2,1,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 688 1 3 0 0 [0,2,3,7])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 3106 2 1 3 0 [1,4,0,3,9,7])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 5478 2 1 0 0 [9,6,5,8,3,2,7,1])) (DF 3) (DF 3) (DF 3))
]
private theorem sl209_ok : checkNarSlice certNarTbl 21922 sl209 = true := rfl

private def sl210 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21606 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 19416 1 3 0 2 [3,2,8,7,9,0,1,5,6])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 2601 3 1 0 0 [8,7,3,2,0])) (DG 6 1))) (DG 1 1))) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 4303 1 0 2 0 [8,2,7,1,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 4309 1 0 2 0 [8,2,7,1,9,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 730 1 3 0 0 [5,3,6,9])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 730 1 0 0 0 [5,2,4,1])) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 689 0 1 0 0 [4,1,5,2])) (DR 6))) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3))) (DF 1)) (DF 0) (SB (SW 757 0 3 0 0 [2,3,7,8])) (DF 0) (DF 0) (SB (SW 704 3 2 0 0 [3,8,9,6])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 4597 3 1 2 0 [7,8,9,3,2,6,5])) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 704 2 3 0 0 [1,4,6,9])) (DF 0))
]
private theorem sl210_ok : checkNarSlice certNarTbl 21923 sl210 = true := rfl

private def sl211 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 21604 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 23223 3 1 0 2 [8,7,9,3,2,0,1,6,5,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DN (SW 373 1 3 0 0 [5,3,9])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DN (SW 473 3 0 0 0 [9,7,1])))) (DG 0 1)) (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1))))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 355 3 2 0 0 [3,9,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 337 2 3 0 0 [1,4,6])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl211_ok : checkNarSlice certNarTbl 21924 sl211 = true := rfl

private def sl212 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21640 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 21605 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 19147 3 1 0 2 [8,7,9,3,2,1,6,5,4])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 3 1))) (DG 1 1))) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 8081 1 0 3 0 [5,2,3,4,1,6,8,7,9])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 356 3 0 0 0 [6,7,1])) (DG 3 1))) (DG 0 1)) (BP 1 (BS 3 (DL 6) (BP 3 (DG 3 1) (DG 3 1))) (DG 0 1))))))) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [5,6,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 473 2 3 0 0 [4,6,7])) (DF 0)) (DF 3) (SB (SW 5478 2 1 0 0 [9,6,5,8,3,2,7,1])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl212_ok : checkNarSlice certNarTbl 21925 sl212 = true := rfl

private def sl213 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21512 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23205 3 1 2 0 [8,9,5,4,3,7,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 5981 0 2 3 0 [3,0,1,2,4,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 2483 1 3 2 0 [0,3,5,8,9])) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 21513 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17370 3 1 2 0 [8,9,7,4,3,6,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10953 0 2 3 0 [3,0,1,2,4,5,6,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 2483 1 2 3 0 [0,3,4,5,6])) (DF 0))
]
private theorem sl213_ok : checkNarSlice certNarTbl 21926 sl213 = true := rfl

private def sl214 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21514 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17368 2 1 3 0 [6,7,5,3,4,8,1,0,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1127 2 3 0 0 [3,6,7,4,9])) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1127 2 3 0 0 [1,5,7,2,8])) (DF 0))
]
private theorem sl214_ok : checkNarSlice certNarTbl 21928 sl214 = true := rfl

private def sl215 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21556 0 1 3 2 [0,2,1,3,4,8,9,5,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21518 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23213 2 1 3 0 [6,7,5,4,3,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 6 0))) (DG 0 1)))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 4683 1 0 3 0 [6,3,4,5,0,1,2,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 10711 1 0 2 0 [8,4,3,0,2,1,9,6,5,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 2188 0 2 3 0 [3,1,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 8142 1 3 2 0 [0,3,4,2,9,1,6,7,5])) (DF 0))
]
private theorem sl215_ok : checkNarSlice certNarTbl 21929 sl215 = true := rfl

private def sl216 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21559 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21519 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23210 2 1 3 0 [6,7,5,3,4,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 1337 1 3 0 0 [6,6,3,4,7,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 6249 0 1 2 0 [2,0,1,4,3,5,6,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,7,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 356 2 3 0 0 [1,7,8])) (DF 0))
]
private theorem sl216_ok : checkNarSlice certNarTbl 21930 sl216 = true := rfl

private def sl217 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21555 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21515 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23630 2 3 0 1 [7,6,9,8,1,2,0,4,5,3])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 7695 0 3 1 0 [6,1,2,7,9,8,3,5,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 8100 2 0 1 0 [9,7,6,2,0,8,4,3,5])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [4,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 8101 2 3 1 0 [1,6,7,2,9,0,4,5,3])) (DF 0))
]
private theorem sl217_ok : checkNarSlice certNarTbl 21931 sl217 = true := rfl

private def sl218 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21554 0 1 3 2 [0,2,1,3,5,4,8,9,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21516 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23217 2 1 3 0 [6,7,4,5,3,9,8,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 4523 3 0 1 0 [7,9,8,1,6,5,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 8711 0 1 2 0 [8,2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 10954 0 2 3 0 [3,0,1,2,4,6,7,5,8,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 356 2 3 0 0 [1,7,8])) (DF 0))
]
private theorem sl218_ok : checkNarSlice certNarTbl 21932 sl218 = true := rfl

private def sl219 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21557 0 1 3 2 [0,2,1,3,4,7,8,9,5,6])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21517 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23221 2 1 3 0 [5,6,4,3,9,8,7,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 5594 1 0 3 0 [5,4,3,1,2,6,8,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [4,6,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 10720 1 0 2 0 [8,3,4,7,0,2,1,9,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 356 2 3 0 0 [1,6,7])) (DF 0))
]
private theorem sl219_ok : checkNarSlice certNarTbl 21933 sl219 = true := rfl

private def sl220 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 9 1) (BP 3 (DN (SW 21558 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 9 1) (BP 3 (DN (SW 21520 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23229 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DN (SW 4365 0 1 3 0 [5,6,3,4,7,8,9])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 4250 2 0 3 0 [3,5,0,2,4,9,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 5589 2 1 0 0 [9,6,5,8,3,4,7,2])) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 3177 1 2 3 0 [0,3,4,2,9,7])) (DF 0))
]
private theorem sl220_ok : checkNarSlice certNarTbl 21934 sl220 = true := rfl

private def sl221 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21529 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 18245 2 3 0 1 [6,5,9,7,8,0,3,4,2])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 3163 2 1 3 0 [1,0,2,4,9,7])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1375 3 2 0 0 [4,4,8,9,3,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 21527 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 22759 2 3 0 1 [6,5,9,7,8,1,0,3,4,2]))) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 4343 1 3 2 0 [0,2,4,3,7,9,6])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 8047 3 2 0 0 [4,8,9,3,6,5,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl221_ok : checkNarSlice certNarTbl 21935 sl221 = true := rfl

private def sl222 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21624 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21528 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23224 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1)) (DG 4 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4358 0 1 3 0 [5,1,0,3,6,7,9])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 8099 2 3 1 0 [1,5,6,9,7,0,3,4,2])) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 10701 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 5589 2 3 0 0 [3,6,5,4,9,8,2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl222_ok : checkNarSlice certNarTbl 21937 sl222 = true := rfl

private def sl223 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 4 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21532 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 18524 2 3 0 1 [6,5,9,7,8,1,3,4,2])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 373 1 2 0 0 [8,3,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 373 1 2 0 0 [8,3,6])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 355 2 3 0 0 [1,6,7])) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 337 3 2 0 0 [4,8,9])) (DF 0) (DF 0) (DF 0))
]
private theorem sl223_ok : checkNarSlice certNarTbl 21938 sl223 = true := rfl

private def sl224 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 21530 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 4 1) (DN (SW 23200 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 2483 1 3 2 0 [0,2,4,8,9])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 4535 3 0 2 0 [4,8,7,9,0,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl224_ok : checkNarSlice certNarTbl 21939 sl224 = true := rfl

private def sl225 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 14423 0 1 2 3 [0,1,3,4,5,6,7,8,9])) (DG 4 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21531 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 23626 2 3 0 1 [6,5,9,7,8,1,0,3,4,2])) (DG 4 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 740 0 3 0 0 [5,6,7,9])) (DG 4 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 356 2 3 0 0 [1,6,7])) (DF 0)) (DF 4) (SB (SW 10701 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,6,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl225_ok : checkNarSlice certNarTbl 21940 sl225 = true := rfl

private def sl226 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 3 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21535 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23176 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 7896 3 0 2 0 [3,8,7,9,2,0,1,6,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 3163 2 1 3 0 [1,0,2,3,9,7])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 21533 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 22631 2 3 1 0 [6,5,4,9,8,7,3,2,1,0]))) (DG 3 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10651 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 4310 2 3 1 0 [1,6,5,9,0,3,2])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl226_ok : checkNarSlice certNarTbl 21941 sl226 = true := rfl

private def sl227 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21625 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21534 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 23130 2 3 1 0 [6,5,4,9,8,7,3,2,1,0])) (DG 3 1)) (DG 3 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1074 3 1 0 0 [6,9,8,5,3])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10702 3 0 2 0 [3,8,7,9,2,0,1,6,4,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 6261 2 3 1 0 [4,6,5,9,7,8,3,2])) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 10708 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 3))
]
private theorem sl227_ok : checkNarSlice certNarTbl 21943 sl227 = true := rfl

private def sl228 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 3 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21538 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 17387 2 1 3 0 [5,6,4,3,2,9,8,7,1])) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 718 2 1 0 0 [9,6,5,8])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 718 2 1 0 0 [9,6,5,8])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 337 3 2 0 0 [3,8,9])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 355 2 3 0 0 [1,6,7])) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl228_ok : checkNarSlice certNarTbl 21944 sl228 = true := rfl

private def sl229 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 21536 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 3 1) (DN (SW 17369 3 1 2 0 [8,9,7,3,2,6,5,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 8749 0 2 3 0 [2,0,1,5,6,3,7,9,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 2483 1 3 2 0 [0,2,3,8,9])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl229_ok : checkNarSlice certNarTbl 21945 sl229 = true := rfl

private def sl230 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 14424 0 1 2 3 [0,1,3,4,5,6,7,8,9])) (DG 3 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 21537 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 23212 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 5 0))) (DG 0 1)))))) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 740 0 3 0 0 [4,6,7,9])) (DG 3 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 2188 0 2 3 0 [2,1,6,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 356 2 3 0 0 [1,6,7])) (DF 0)) (DF 3) (SB (SW 10708 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))
]
private theorem sl230_ok : checkNarSlice certNarTbl 21946 sl230 = true := rfl

private def sl231 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21574 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23890 1 3 2 0 [4,3,2,8,9,7,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 7890 3 1 0 0 [6,9,8,7,4,3,2,5,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 472 3 2 0 0 [7,9,5])) (DF 0)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 7898 3 0 2 0 [4,8,7,9,2,0,1,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl231_ok : checkNarSlice certNarTbl 21947 sl231 = true := rfl

private def sl232 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21572 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 17101 3 1 2 0 [8,9,7,4,3,2,6,0,1]))) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 740 0 2 0 0 [7,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 8041 3 1 0 0 [6,9,8,7,4,3,2,5,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 792 3 2 0 0 [7,9,6,5])) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 10653 3 0 2 0 [4,8,7,9,2,0,1,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl232_ok : checkNarSlice certNarTbl 21948 sl232 = true := rfl

private def sl233 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 4 1)) (BP 3 (DG 7 0) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 7 0) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 4 1)) (BP 3 (DG 6 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21581 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1)) (BP 3 (DN (SW 21577 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23942 1 2 3 0 [3,4,2,6,5,8,9,7,0,1])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10650 1 0 2 0 [8,4,2,3,7,0,1,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10659 1 2 0 0 [8,4,3,2,9,6,5,7,0,1])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1))))))) (DF 4)) (DF 1) (SB (SW 7735 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 473 3 2 0 0 [7,9,5])) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 7739 3 0 2 0 [4,8,7,9,2,0,1,3,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl233_ok : checkNarSlice certNarTbl 21949 sl233 = true := rfl

private def sl234 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 7 0)) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DG 7 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 6 1)) (BP 3 (DG 4 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 21579 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 4 1) (DN (SW 21575 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 4 1) (DN (SW 23208 3 1 2 0 [8,9,7,4,3,2,6,5,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 740 0 2 0 0 [7,9,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 7990 3 1 0 0 [6,9,8,7,4,3,5,0,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 1129 2 3 0 0 [1,5,6,9,7])) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 8759 0 2 3 0 [2,0,1,3,6,4,7,9,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl234_ok : checkNarSlice certNarTbl 21950 sl234 = true := rfl

private def sl235 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21584 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23828 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 472 3 2 0 0 [8,9,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 472 3 2 0 0 [7,9,4])) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (SB (SW 7888 3 1 0 0 [6,9,8,7,5,3,2,4,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl235_ok : checkNarSlice certNarTbl 21951 sl235 = true := rfl

private def sl236 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21582 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 22994 3 1 2 0 [8,9,7,3,2,6,5,4,0,1]))) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 740 0 2 0 0 [7,9,4,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 792 3 2 0 0 [8,9,6,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 792 3 2 0 0 [7,9,6,4])) (DF 0)) (DF 1) (SB (SW 10644 3 1 0 0 [6,9,8,7,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl236_ok : checkNarSlice certNarTbl 21952 sl236 = true := rfl

private def sl237 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (BP 3 (DG 6 1) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 3 1)) (BP 3 (DG 7 0) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 7 0) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (BP 3 (DG 6 1) (DG 3 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21591 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 3 (DN (SW 21587 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 23856 2 1 3 0 [5,6,4,3,2,9,8,7,1,0])) (DG 3 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 10655 1 0 2 0 [8,3,2,7,0,1,9,5,4,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 5638 1 0 2 0 [8,3,2,7,0,1,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1))))))) (DF 3)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 473 3 2 0 0 [8,9,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 473 3 2 0 0 [7,9,4])) (DF 0)) (DF 1) (SB (SW 3009 3 0 1 0 [6,9,7,4,1,5])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl237_ok : checkNarSlice certNarTbl 21953 sl237 = true := rfl

private def sl238 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (BP 3 (DG 3 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 7 0)) (BP 3 (DG 3 1) (DG 7 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 3 1) (DG 7 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 6 1)) (BP 3 (DG 3 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 21589 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (BP 3 (DG 3 1) (DN (SW 21585 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 3 1) (DN (SW 23211 3 1 2 0 [8,9,7,3,2,6,5,4,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 5 0) (DG 1 1))) (DG 0 1)))))) (TR (D (BS 0 (DL 7) (BP 0 (BS 1 (BP 1 (BS 2 (DL 9) (BP 2 (DN (SW 740 0 2 0 0 [7,9,4,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 356 3 2 0 0 [3,9,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (SB (SW 1129 2 3 0 0 [1,4,6,9,7])) (DF 0)) (DF 1) (SB (SW 8146 1 0 3 0 [5,2,3,4,0,1,6,7,9])) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))
]
private theorem sl238_ok : checkNarSlice certNarTbl 21954 sl238 = true := rfl

private def st_21955 : NState := [(NF [0,1,0] [[0],[]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 7 7),(NF [0,3,0] [[0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0,0]] [] [] 7 7),(NF [1,3,1] [[0],[0,0]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0,0],[0]] [] [] 7 7),(NF [2,3,2] [[0,0],[0,0]] [] [] 7 7),(NF [3,0,3] [[0],[0]] [] [] 7 7),(NF [3,1,3] [[0,0],[0]] [] [] 7 7)]
private def t135 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 7 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21974 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23415 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23490 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24020 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 22181 2 0 3 1 [5,7,6,1,2,0,8,9,3,4])) (DG 4 1))) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23497 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) (DG 4 1))) (DG 3 1)))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 9) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 10495 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 10519 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10705 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DN (SW 10714 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1)))))) (BP 0 (BS 1 (DL 9) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1199 0 1 0 0 [8,8,2,0,9,4])) (DG 3 1))))) (DG 2 0))))) (DF 2))
private theorem t135_ok : checkNarTree certNarTbl st_21955 7 t135 = true := rfl
private def t134 : NarTree := FR 2 t135 (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 10494 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 10518 0 3 1 0 [5,1,2,0,7,8,9,6,4,3])) (DG 2 1))))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 10704 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 10713 0 3 1 0 [5,1,2,0,7,8,9,6,4,3])) (DG 2 1)))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 1199 0 1 0 0 [5,5,1,0,6,3])) (DG 4 1))))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2))) (DF 1)
private theorem t134_ok : checkNarTree certNarTbl st_21955 3 t134 = true := checkNarTree_freeze_fast_of rfl t135_ok rfl
private def t133 : NarTree := FR 1 t134 (DF 3) (SB (SW 1120 2 3 0 0 [3,6,7,4,9])) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 705 2 3 0 0 [3,6,7,9])) (DF 0)
private theorem t133_ok : checkNarTree certNarTbl st_21955 1 t133 = true := checkNarTree_freeze_fast_of rfl t134_ok rfl
private def t132 : NarTree := FR 0 t133 (DF 5) (SB (SW 1104 2 3 0 0 [1,5,7,2,8])) (DF 1) (DF 0) (SB (SW 1120 2 3 0 0 [1,5,7,2,8])) (DF 0) (SB (SW 757 1 2 0 0 [0,1,6,5])) (DF 1)
private theorem t132_ok : checkNarTree certNarTbl st_21955 0 t132 = true := checkNarTree_freeze_fast_of rfl t133_ok rfl
private theorem st_21955_ok : ∃ st tr, certNarTbl.get 21955 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21955) (tr := t132) rfl (checkNarRoot_of rfl t132_ok)

private def sl239 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21959 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])))) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 22543 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22682 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23567 3 0 1 2 [8,9,2,0,1,4,3,7,5,6])))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DL 7) (BP 3 (DG 2 1) (DN (SW 10489 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])))) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 707 3 1 0 0 [7,9,6,3])))))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 8141 0 1 3 0 [5,1,0,2,6,3,4,8,9])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 707 3 1 0 0 [7,9,6,3]))))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))))) (DG 1 0))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 337 2 3 0 0 [3,6,7])) (DF 0)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 8) (DF 0) (DF 2) (DF 1))
]
private theorem sl239_ok : checkNarSlice certNarTbl 21956 sl239 = true := rfl

private def sl240 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DG 9 0))) (DG 1 1)) (BP 2 (BS 3 (DG 9 1) (BP 3 (DG 2 1) (DN (SW 21958 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])))) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 22542 0 3 2 1 [2,1,0,7,9,8,5,6,4,3])))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22680 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23561 3 0 2 1 [7,9,8,2,1,0,5,6,4,3])))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 2 1) (DG 9 0)) (BP 3 (DG 2 1) (DN (SW 4191 0 1 3 0 [5,1,0,2,6,4,9])))) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 473 3 1 0 0 [9,8,3])))))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 4344 0 1 3 0 [5,1,0,2,6,4,9])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 473 3 1 0 0 [9,8,3]))))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))))) (DG 1 0))))) (DF 1)) (DF 3) (DF 8) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 355 3 2 0 0 [4,9,6])) (DF 0)) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 7) (DF 0) (DF 2) (DF 1))
]
private theorem sl240_ok : checkNarSlice certNarTbl 21957 sl240 = true := rfl

private def sl241 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21973 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 7 0) (BP 3 (DN (SW 21967 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23043 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23192 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23909 3 0 1 2 [8,9,2,0,1,4,3,7,5,6])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 7925 0 3 1 0 [5,1,2,7,8,9,6,4,3])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 356 3 1 0 0 [7,9,3])) (DG 2 1))))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 5589 3 0 1 0 [7,8,9,5,2,1,6,3])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 356 3 1 0 0 [7,9,3])) (DG 2 1)))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))))) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 4191 0 1 2 0 [8,2,0,1,9,3,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 473 2 3 0 0 [6,7,9])) (DF 0)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 8) (DF 0) (DF 2) (DF 1))
]
private theorem sl241_ok : checkNarSlice certNarTbl 21958 sl241 = true := rfl

private def sl242 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 9 1) (BP 3 (DN (SW 21972 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 9 1) (BP 3 (DN (SW 21966 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23042 0 3 2 1 [2,1,0,7,9,8,5,6,4,3])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23184 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23906 3 0 1 2 [7,8,9,2,0,1,4,3,5,6])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DN (SW 10491 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 1129 1 3 0 0 [6,3,4,8,9])) (DG 2 1))))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 10702 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 1129 1 3 0 0 [6,3,4,8,9])) (DG 2 1)))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DG 2 1))))) (DG 1 0))))) (DF 1)) (DF 3) (DF 8) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 776 3 2 0 0 [4,8,9,6])) (DF 0)) (DF 2) (SB (SW 10489 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 7) (DF 0) (DF 2) (DF 1))
]
private theorem sl242_ok : checkNarSlice certNarTbl 21959 sl242 = true := rfl

private def sl243 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23477 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22489 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 4 1)) (DG 2 0)) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 8116 1 3 0 0 [6,3,4,7,9,8,5,2,1])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 1 0))))) (DF 1)) (DF 2) (DF 2) (SB (SW 11170 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 4) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1))
]
private theorem sl243_ok : checkNarSlice certNarTbl 21960 sl243 = true := rfl

private def sl244 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23476 0 3 2 1 [2,1,0,7,9,8,5,6,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22488 0 3 2 1 [2,1,0,7,9,8,5,6,4,3])) (DG 4 1)) (DG 2 0)) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 9) (DF 1)) (DF 3) (DF 4) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 2) (DF 2) (SB (SW 11054 2 0 1 0 [9,5,6,7,1,2,0,8,3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22431 3 0 1 2 [8,9,2,0,1,4,3,7,5,6]))) (DG 2 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 774 1 3 0 0 [6,3,4,9]))) (DG 2 0))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 1 0))))) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 4) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1))
]
private theorem sl244_ok : checkNarSlice certNarTbl 21961 sl244 = true := rfl

private def sl245 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 16168 3 0 2 1 [7,9,8,2,1,5,6,4,3]))) (DG 2 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 1)))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 774 1 3 0 0 [6,3,4,8]))) (DG 2 0))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 1 0))))) (DF 1)) (DF 3) (DF 4) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1))
]
private theorem sl245_ok : checkNarSlice certNarTbl 21963 sl245 = true := rfl

private def sl246 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (BP 2 (DG 3 1) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23099 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 0 0) (BP 1 (DG 4 0) (BS 2 (DG 1 0) (BP 2 (DN (SW 2553 0 1 2 0 [2,0,1,4,7])) (DG 1 1)))))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 689 1 3 0 0 [6,3,7,9])) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1)) (DF 3) (DF 4) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 5) (DF 2) (DF 1) (DF 0) (DF 2) (DF 0) (DF 2) (DF 1))
]
private theorem sl246_ok : checkNarSlice certNarTbl 21964 sl246 = true := rfl

private def sl247 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DG 7 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DG 2 1) (DN (SW 21955 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])))))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 22498 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])))))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22589 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23542 2 0 3 1 [5,7,6,1,2,0,8,9,3,4]))))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 1127 2 3 0 0 [3,6,7,4,9])) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 1) (SB (SW 1112 2 3 0 0 [1,5,7,2,8])) (DF 0) (DF 5) (DF 0) (DF 1) (SB (SW 740 1 2 0 0 [0,1,6,5])))
]
private theorem sl247_ok : checkNarSlice certNarTbl 21965 sl247 = true := rfl

private def sl248 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21969 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 7 0) (BP 3 (DN (SW 21956 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22524 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1))))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22642 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23549 2 0 3 1 [5,7,6,1,2,0,8,9,3,4])) (DG 2 1)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 1168 0 3 0 0 [5,1,2,7,7,8])) (DG 2 1))) (DG 3 0))) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (SB (SW 10491 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 356 2 3 0 0 [3,7,9])) (DF 0)) (DF 5) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2))
]
private theorem sl248_ok : checkNarSlice certNarTbl 21966 sl248 = true := rfl

private def sl249 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 9 1) (BP 3 (DN (SW 21968 0 1 3 2 [0,2,1,4,3,7,8,9,5,6])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 9 1) (BP 3 (DN (SW 21957 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 22527 0 2 3 1 [1,2,0,5,6,7,9,8,3,4])) (DG 2 1))))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22650 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23566 2 0 1 3 [5,6,1,0,2,3,4,9,7,8])) (DG 2 1)))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (BP 3 (DN (SW 4638 3 0 1 0 [9,7,8,2,1,0,3])) (DG 2 1))) (DG 3 0))) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (SB (SW 4247 2 0 3 0 [3,5,0,2,4,9,8])) (DF 0)) (DF 2) (SB (SW 7925 0 2 1 0 [7,2,1,9,5,6,8,3,4])) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2))
]
private theorem sl249_ok : checkNarSlice certNarTbl 21967 sl249 = true := rfl

private def sl250 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 7 1) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21964 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 9 0) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 12125 0 1 2 3 [0,1,2,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2))
]
private theorem sl250_ok : checkNarSlice certNarTbl 21968 sl250 = true := rfl

private def sl251 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 7 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21960 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 9) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 7 0)) (BP 2 (DG 1 1) (DN (SW 11170 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])))) (DG 4 0))) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 9 0)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 21961 0 1 2 3 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (BP 1 (BS 2 (DL 9) (BP 2 (DG 1 1) (DN (SW 11054 2 0 1 0 [9,5,6,7,1,2,0,8,3,4])))) (DG 4 0))) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2))
]
private theorem sl251_ok : checkNarSlice certNarTbl 21970 sl251 = true := rfl

private def sl252 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 2038 2 1 3 0 [6,7,4])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21962 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (DG 4 0)) (DL 9)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 214 1 3 0 0 [6,4])) (DG 2 1)) (DG 2 0)) (DG 3 0))) (DG 1 0)) (DL 5))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2))
]
private theorem sl252_ok : checkNarSlice certNarTbl 21972 sl252 = true := rfl

private def sl253 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11489 0 1 3 2 [0,2,1,8,6])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 21963 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)))) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (TR (D (BS 0 (BP 0 (BS 1 (DL 6) (BP 1 (BS 3 (BP 3 (DN (SW 214 1 3 0 0 [6,4])) (DG 2 1)) (DG 2 0)) (DG 3 0))) (DG 1 0)) (DL 5)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DL 9)) (DG 4 0)) (DL 8)) (DG 2 0)) (DL 7))) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 0) (DF 0) (DF 3) (DF 3) (DF 4) (DF 0)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 5) (DF 0) (DF 1) (DF 2))
]
private theorem sl253_ok : checkNarSlice certNarTbl 21973 sl253 = true := rfl

private def st_21974 : NState := [(NF [0,1,0] [[0],[]] [] [] 7 7),(NF [0,2,0] [[0],[2]] [] [] 7 7),(NF [0,3,0] [[0],[2]] [] [] 7 7),(NF [1,2,1] [[0],[2,0]] [] [] 1 7),(NF [1,3,1] [[0],[2,0]] [] [] 1 7),(NF [2,0,2] [[2],[0]] [] [] 1 7),(NF [2,1,2] [[2,0],[0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2],[0]] [] [] 1 7),(NF [3,1,3] [[2,0],[0]] [] [] 1 7)]
private def t139 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 23876 2 0 3 1 [5,7,6,1,2,0,8,9,3,4])) (DG 2 1)) (BP 3 (DN (SW 23075 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 23074 0 2 1 3 [1,0,2,5,6,7,3,4,8,9])) (DG 2 1)) (BP 3 (DN (SW 23028 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23033 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1))) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 21993 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21971 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 21970 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 3 (DN (SW 21965 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 23025 0 2 3 1 [1,2,0,5,7,6,8,9,3,4])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23150 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23935 2 0 3 1 [5,7,6,1,2,0,8,9,3,4])) (DG 2 1))) (DG 1 1)))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))))))) (DF 2) (SB (SW 10495 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 11322 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 4 0)) (DL 9)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2))
private theorem t139_ok : checkNarTree certNarTbl st_21974 7 t139 = true := rfl
private def t138 : NarTree := FR 1 t139 (DF 3) (DF 6) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 773 2 3 0 0 [3,6,7,4])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 53 2 0 0 0 [3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 3) (SB (SW 11199 2 0 3 0 [3,6,5,7,1,0,2,4,8,9])) (DF 0)
private theorem t138_ok : checkNarTree certNarTbl st_21974 5 t138 = true := checkNarTree_freeze_fast_of rfl t139_ok rfl
private def t137 : NarTree := FR 2 t138 (DF 1) (SB (SW 10494 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DF 1) (DF 1) (TR (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 11321 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1)) (DL 7)) (DG 3 0)) (DL 6)) (DG 1 0)) (DL 5))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 0) (DF 0) (DF 3) (DF 3) (DF 3) (DF 0))) (DF 1) (DF 1) (DF 1)
private theorem t137_ok : checkNarTree certNarTbl st_21974 1 t137 = true := checkNarTree_freeze_fast_of rfl t138_ok rfl
private def t136 : NarTree := FR 0 t137 (SB (SW 1092 2 3 0 0 [1,5,7,2,8])) (DF 1) (DF 1) (DF 0) (DF 5) (DF 0) (DF 1) (DF 1)
private theorem t136_ok : checkNarTree certNarTbl st_21974 0 t136 = true := checkNarTree_freeze_fast_of rfl t137_ok rfl
private theorem st_21974_ok : ∃ st tr, certNarTbl.get 21974 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21974) (tr := t136) rfl (checkNarRoot_of rfl t136_ok)

private def st_21975 : NState := [(NF [0,1,0] [[0],[]] [] [] 7 7),(NF [0,2,0] [[0,0],[0]] [] [] 7 7),(NF [0,3,0] [[0,0],[0]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[0],[0,0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0,0],[0,0]] [] [] 7 7),(NF [3,0,3] [[0],[0,0]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7)]
private def t142 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23424 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 24018 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 21994 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23478 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23496 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) (DG 4 1))) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 22178 0 1 2 3 [0,1,2,3,4,5,6,7,8,9])) (DG 7 1))) (BS 3 (DG 2 0) (DG 7 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 10526 1 2 0 0 [9,4,3,6,7,5,8,0,1,2])) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (DN (SW 10692 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3183 0 1 2 0 [8,9,4,3,5,7])) (DG 1 1))) (DG 4 0))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 10522 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 10691 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1)))) (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 8135 0 1 3 0 [5,1,0,2,6,3,4,7,9])) (DG 2 1))) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2))) (DF 1))
private theorem t142_ok : checkNarTree certNarTbl st_21975 3 t142 = true := rfl
private def t141 : NarTree := FR 1 t142 (DF 6) (SB (SW 1104 2 3 0 0 [3,6,7,4,9])) (DF 0) (DF 0) (SB (SW 1120 2 3 0 0 [3,6,7,4,9])) (DF 3) (SB (SW 772 2 3 0 0 [3,6,7,4])) (DF 0)
private theorem t141_ok : checkNarTree certNarTbl st_21975 1 t141 = true := checkNarTree_freeze_fast_of rfl t142_ok rfl
private def t140 : NarTree := FR 0 t141 (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 10981 2 1 3 0 [1,5,6,7,0,3,4,2,9,8])) (DF 1)
private theorem t140_ok : checkNarTree certNarTbl st_21975 0 t140 = true := checkNarTree_freeze_fast_of rfl t141_ok rfl
private theorem st_21975_ok : ∃ st tr, certNarTbl.get 21975 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_21975) (tr := t140) rfl (checkNarRoot_of rfl t140_ok)

private def sl254 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22549 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23539 3 1 0 2 [9,8,4,3,2,0,1,7,6,5])))) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (BS 3 (DG 2 0) (DG 7 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 7924 1 3 0 0 [6,3,4,7,9,8,5,0,1])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 7975 3 0 1 0 [7,8,5,2,1,0,6,4,3]))))) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 9) (DF 3) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl254_ok : checkNarSlice certNarTbl 21976 sl254 = true := rfl

private def sl255 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22545 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23536 3 1 0 2 [8,7,9,4,3,2,0,1,6,5])))) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (BS 3 (DG 2 0) (DG 9 1)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 4193 1 3 0 0 [6,3,4,8,9,7,5])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 4604 3 0 1 0 [9,7,8,2,1,0,3]))))) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 8) (DF 3) (DF 4) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl255_ok : checkNarSlice certNarTbl 21977 sl255 = true := rfl

private def sl256 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23050 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23905 3 0 1 2 [8,9,2,0,1,4,3,7,5,6])) (DG 2 1))) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (BS 3 (DG 2 0) (DG 7 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 10512 1 3 0 0 [6,3,4,7,9,8,5,0,2,1])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 8102 3 0 1 0 [7,8,5,2,1,0,6,4,3])) (DG 2 1)))) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 471 0 2 0 0 [2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 9) (DF 3) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl256_ok : checkNarSlice certNarTbl 21978 sl256 = true := rfl

private def sl257 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23046 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 23901 3 0 1 2 [7,8,9,2,0,1,4,3,5,6])) (DG 2 1))) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (BS 3 (DG 2 0) (DG 9 1)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 10515 1 3 0 0 [6,3,4,8,9,7,5,0,2,1])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 10689 0 1 3 0 [5,1,0,2,6,3,4,7,8,9])) (DG 2 1)))) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 8) (DF 3) (DF 4) (DF 0)) (DF 2) (SB (SW 10377 0 1 2 0 [7,2,0,1,8,4,3,9,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl257_ok : checkNarSlice certNarTbl 21979 sl257 = true := rfl

private def sl258 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23471 0 3 1 2 [2,0,1,7,8,9,4,3,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22150 3 1 0 2 [8,7,9,4,3,2,0,1,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22163 3 0 1 2 [7,8,9,2,0,1,4,3,5,6])) (DG 4 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22179 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 9 0)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22000 1 3 2 0 [4,3,8,9,7,6,5,0,2,1])) (DG 9 0)) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1091 0 1 0 0 [5,1,0,6,3])) (DG 9 0)) (DG 2 0)))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 4) (DF 3) (DF 4) (DF 0)) (DF 2) (DF 2) (SB (SW 11053 2 1 0 0 [9,6,5,8,3,4,7,1,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 8868 2 1 3 0 [1,5,6,0,3,4,2,9,7])) (DF 1))
]
private theorem sl258_ok : checkNarSlice certNarTbl 21980 sl258 = true := rfl

private def sl259 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23472 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22487 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22164 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 4 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 22008 0 3 1 2 [2,0,1,8,9,4,3,5,7,6])) (DG 7 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 22034 0 1 3 2 [0,2,1,4,3,8,9,5,6,7])) (DG 7 1)) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (SB (SW 1539 0 3 0 0 [5,5,1,2,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 5698 0 3 1 0 [5,1,2,0,7,8,6,4])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (DF 2) (SB (SW 11066 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 4) (DF 3) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 8455 1 2 3 0 [0,3,1,6,5,7,2,9,8])) (DF 1))
]
private theorem sl259_ok : checkNarSlice certNarTbl 21981 sl259 = true := rfl

private def sl260 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22331 3 0 1 2 [8,9,2,0,1,4,3,7,5,6]))) (DG 2 0)) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (SB (SW 360 3 0 0 0 [7,8,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 845 3 0 0 0 [7,7,8,5,1]))) (DG 2 0))) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 4) (DF 3) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 22493 1 3 2 0 [4,3,8,9,7,6,5,0,2,1]))) (DG 2 0)) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 4336 0 3 1 0 [5,1,2,0,7,9,6]))) (DG 2 0))) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 4) (DF 3) (DF 4) (DF 0)) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl260_ok : checkNarSlice certNarTbl 21982 sl260 = true := rfl

private def sl261 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23023 1 3 2 0 [4,3,9,8,6,7,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DL 6) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 4338 0 3 1 0 [5,1,2,0,7,8,9])) (DG 2 1)) (DG 2 0))) (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (DG 3 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 1 0) (BP 2 (DN (SW 344 0 1 0 0 [8,0,9])) (DG 1 1)))) (DL 9)) (BS 1 (DG 0 0) (DL 9))) (DL 8))) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 4) (DF 3) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl261_ok : checkNarSlice certNarTbl 21984 sl261 = true := rfl

private def sl262 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 23090 0 3 1 2 [2,0,1,7,8,9,4,3,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (DG 2 0)))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 1 0) (BP 2 (DN (SW 344 0 1 0 0 [7,0,8])) (DG 1 1)))) (DL 8)) (BS 1 (DG 0 0) (DL 8))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 9) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1)) (DF 6) (DF 4) (DF 0) (DF 0) (DF 4) (DF 3) (DF 4) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 22513 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 23530 2 0 1 3 [5,6,7,1,0,2,3,4,8,9]))))))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 0) (DF 0) (DF 6) (DF 3) (DF 3) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 1) (DF 1) (SB (SW 773 2 3 0 0 [1,5,7,2])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1))
]
private theorem sl262_ok : checkNarSlice certNarTbl 21985 sl262 = true := rfl

private def sl263 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22531 1 2 3 0 [3,4,6,7,5,9,8,0,1,2])) (DG 2 1))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23531 2 0 1 3 [5,6,7,1,0,2,3,4,8,9])) (DG 2 1)))))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (SB (SW 10378 0 1 2 0 [8,2,0,1,9,4,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 0) (DF 0) (DF 6) (DF 3) (DF 3) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 22536 1 2 3 0 [3,4,6,5,8,9,7,0,1,2])) (DG 2 1))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 23538 2 1 0 3 [6,5,3,4,1,0,2,9,8,7])) (DG 2 1)))))) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 9) (DF 1) (DF 1)) (DF 6) (DF 3) (DF 0) (DF 0) (DF 6) (DF 3) (DF 3) (DF 0)) (DF 2) (SB (SW 1375 0 2 0 0 [7,7,2,1,9,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1))
]
private theorem sl263_ok : checkNarSlice certNarTbl 21987 sl263 = true := rfl

theorem nar_part51_ok : ∀ i, 21608 ≤ i → i < 21989 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 21829
  · 
    by_cases h1 : i < 21742
    · 
      by_cases h2 : i < 21680
      · 
        by_cases h3 : i < 21643
        · 
          by_cases h4 : i < 21626
          · 
            by_cases h5 : i < 21616
            · 
              by_cases h6 : i < 21612
              · 
                by_cases h7 : i < 21610
                · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 21610; omega)
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 21612; omega)
              · 
                by_cases h8 : i < 21614
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 21614; omega)
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 21616; omega)
            · 
              by_cases h9 : i < 21620
              · 
                by_cases h10 : i < 21618
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 21618; omega)
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 21620; omega)
              · 
                by_cases h11 : i < 21622
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 21622; omega)
                · 
                  by_cases h12 : i < 21624
                  · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 21624; omega)
                  · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 21626; omega)
          · 
            by_cases h13 : i < 21632
            · 
              by_cases h14 : i < 21628
              · 
                by_cases h15 : i < 21627
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 21627; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 21628; omega)
              · 
                by_cases h16 : i < 21630
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 21630; omega)
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 21632; omega)
            · 
              by_cases h17 : i < 21636
              · 
                by_cases h18 : i < 21634
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 21634; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 21636; omega)
              · 
                by_cases h19 : i < 21638
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 21638; omega)
                · 
                  by_cases h20 : i < 21641
                  · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 21641; omega)
                  · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 21643; omega)
        · 
          by_cases h21 : i < 21656
          · 
            by_cases h22 : i < 21648
            · 
              by_cases h23 : i < 21646
              · 
                by_cases h24 : i < 21645
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 21645; omega)
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 21646; omega)
              · 
                by_cases h25 : i < 21647
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 21647; omega)
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 21648; omega)
            · 
              by_cases h26 : i < 21651
              · 
                by_cases h27 : i < 21650
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 21650; omega)
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 21651; omega)
              · 
                by_cases h28 : i < 21652
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 21652; omega)
                · 
                  by_cases h29 : i < 21654
                  · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 21654; omega)
                  · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 21656; omega)
          · 
            by_cases h30 : i < 21667
            · 
              by_cases h31 : i < 21659
              · 
                by_cases h32 : i < 21657
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 21657; omega)
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 21659; omega)
              · 
                by_cases h33 : i < 21662
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 21662; omega)
                · 
                  by_cases h34 : i < 21664
                  · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 21664; omega)
                  · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 21667; omega)
            · 
              by_cases h35 : i < 21674
              · 
                by_cases h36 : i < 21670
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 21670; omega)
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 21674; omega)
              · 
                by_cases h37 : i < 21676
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 21676; omega)
                · 
                  by_cases h38 : i < 21678
                  · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 21678; omega)
                  · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 21680; omega)
      · 
        by_cases h39 : i < 21711
        · 
          by_cases h40 : i < 21693
          · 
            by_cases h41 : i < 21686
            · 
              by_cases h42 : i < 21684
              · 
                by_cases h43 : i < 21682
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 21682; omega)
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 21684; omega)
              · 
                by_cases h44 : i < 21685
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 21685; omega)
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 21686; omega)
            · 
              by_cases h45 : i < 21689
              · 
                by_cases h46 : i < 21687
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 21687; omega)
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 21689; omega)
              · 
                by_cases h47 : i < 21691
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 21691; omega)
                · 
                  by_cases h48 : i < 21692
                  · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 21692; omega)
                  · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 21693; omega)
          · 
            by_cases h49 : i < 21701
            · 
              by_cases h50 : i < 21695
              · 
                by_cases h51 : i < 21694
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 21694; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 21695; omega)
              · 
                by_cases h52 : i < 21697
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 21697; omega)
                · 
                  by_cases h53 : i < 21699
                  · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 21699; omega)
                  · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 21701; omega)
            · 
              by_cases h54 : i < 21705
              · 
                by_cases h55 : i < 21703
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 21703; omega)
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 21705; omega)
              · 
                by_cases h56 : i < 21707
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 21707; omega)
                · 
                  by_cases h57 : i < 21709
                  · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 21709; omega)
                  · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 21711; omega)
        · 
          by_cases h58 : i < 21727
          · 
            by_cases h59 : i < 21719
            · 
              by_cases h60 : i < 21715
              · 
                by_cases h61 : i < 21713
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 21713; omega)
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 21715; omega)
              · 
                by_cases h62 : i < 21717
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 21717; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 21719; omega)
            · 
              by_cases h63 : i < 21723
              · 
                by_cases h64 : i < 21721
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 21721; omega)
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 21723; omega)
              · 
                by_cases h65 : i < 21725
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 21725; omega)
                · 
                  by_cases h66 : i < 21726
                  · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 21726; omega)
                  · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 21727; omega)
          · 
            by_cases h67 : i < 21734
            · 
              by_cases h68 : i < 21730
              · 
                by_cases h69 : i < 21728
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 21728; omega)
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 21730; omega)
              · 
                by_cases h70 : i < 21732
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 21732; omega)
                · 
                  by_cases h71 : i < 21733
                  · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 21733; omega)
                  · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 21734; omega)
            · 
              by_cases h72 : i < 21738
              · 
                by_cases h73 : i < 21736
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 21736; omega)
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 21738; omega)
              · 
                by_cases h74 : i < 21740
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 21740; omega)
                · 
                  by_cases h75 : i < 21741
                  · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 21741; omega)
                  · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 21742; omega)
    · 
      by_cases h76 : i < 21781
      · 
        by_cases h77 : i < 21762
        · 
          by_cases h78 : i < 21752
          · 
            by_cases h79 : i < 21747
            · 
              by_cases h80 : i < 21745
              · 
                by_cases h81 : i < 21744
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 21744; omega)
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 21745; omega)
              · 
                by_cases h82 : i < 21746
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 21746; omega)
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 21747; omega)
            · 
              by_cases h83 : i < 21749
              · 
                by_cases h84 : i < 21748
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 21748; omega)
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 21749; omega)
              · 
                by_cases h85 : i < 21750
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 21750; omega)
                · 
                  by_cases h86 : i < 21751
                  · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 21751; omega)
                  · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 21752; omega)
          · 
            by_cases h87 : i < 21757
            · 
              by_cases h88 : i < 21754
              · 
                by_cases h89 : i < 21753
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 21753; omega)
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 21754; omega)
              · 
                by_cases h90 : i < 21755
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 21755; omega)
                · 
                  by_cases h91 : i < 21756
                  · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 21756; omega)
                  · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 21757; omega)
            · 
              by_cases h92 : i < 21759
              · 
                by_cases h93 : i < 21758
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 21758; omega)
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 21759; omega)
              · 
                by_cases h94 : i < 21760
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 21760; omega)
                · 
                  by_cases h95 : i < 21761
                  · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 21761; omega)
                  · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 21762; omega)
        · 
          by_cases h96 : i < 21771
          · 
            by_cases h97 : i < 21766
            · 
              by_cases h98 : i < 21764
              · 
                by_cases h99 : i < 21763
                · exact (by omega : 21762 = i) ▸ st_21762_ok
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 21764; omega)
              · 
                by_cases h100 : i < 21765
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 21765; omega)
                · exact (by omega : 21765 = i) ▸ st_21765_ok
            · 
              by_cases h101 : i < 21768
              · 
                by_cases h102 : i < 21767
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 21767; omega)
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 21768; omega)
              · 
                by_cases h103 : i < 21769
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 21769; omega)
                · 
                  by_cases h104 : i < 21770
                  · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 21770; omega)
                  · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 21771; omega)
          · 
            by_cases h105 : i < 21776
            · 
              by_cases h106 : i < 21773
              · 
                by_cases h107 : i < 21772
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 21772; omega)
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 21773; omega)
              · 
                by_cases h108 : i < 21774
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 21774; omega)
                · 
                  by_cases h109 : i < 21775
                  · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 21775; omega)
                  · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 21776; omega)
            · 
              by_cases h110 : i < 21778
              · 
                by_cases h111 : i < 21777
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 21777; omega)
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 21778; omega)
              · 
                by_cases h112 : i < 21779
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 21779; omega)
                · 
                  by_cases h113 : i < 21780
                  · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 21780; omega)
                  · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 21781; omega)
      · 
        by_cases h114 : i < 21802
        · 
          by_cases h115 : i < 21790
          · 
            by_cases h116 : i < 21785
            · 
              by_cases h117 : i < 21783
              · 
                by_cases h118 : i < 21782
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 21782; omega)
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 21783; omega)
              · 
                by_cases h119 : i < 21784
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 21784; omega)
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 21785; omega)
            · 
              by_cases h120 : i < 21787
              · 
                by_cases h121 : i < 21786
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 21786; omega)
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 21787; omega)
              · 
                by_cases h122 : i < 21788
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 21788; omega)
                · 
                  by_cases h123 : i < 21789
                  · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 21789; omega)
                  · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 21790; omega)
          · 
            by_cases h124 : i < 21796
            · 
              by_cases h125 : i < 21792
              · 
                by_cases h126 : i < 21791
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 21791; omega)
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 21792; omega)
              · 
                by_cases h127 : i < 21793
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 21793; omega)
                · 
                  by_cases h128 : i < 21794
                  · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 21794; omega)
                  · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 21796; omega)
            · 
              by_cases h129 : i < 21799
              · 
                by_cases h130 : i < 21798
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 21798; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 21799; omega)
              · 
                by_cases h131 : i < 21800
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 21800; omega)
                · 
                  by_cases h132 : i < 21801
                  · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 21801; omega)
                  · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 21802; omega)
        · 
          by_cases h133 : i < 21817
          · 
            by_cases h134 : i < 21810
            · 
              by_cases h135 : i < 21806
              · 
                by_cases h136 : i < 21804
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 21804; omega)
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 21806; omega)
              · 
                by_cases h137 : i < 21808
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 21808; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 21810; omega)
            · 
              by_cases h138 : i < 21814
              · 
                by_cases h139 : i < 21812
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 21812; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 21814; omega)
              · 
                by_cases h140 : i < 21815
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 21815; omega)
                · 
                  by_cases h141 : i < 21816
                  · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 21816; omega)
                  · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 21817; omega)
          · 
            by_cases h142 : i < 21823
            · 
              by_cases h143 : i < 21820
              · 
                by_cases h144 : i < 21818
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 21818; omega)
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 21820; omega)
              · 
                by_cases h145 : i < 21821
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 21821; omega)
                · 
                  by_cases h146 : i < 21822
                  · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 21822; omega)
                  · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 21823; omega)
            · 
              by_cases h147 : i < 21826
              · 
                by_cases h148 : i < 21824
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 21824; omega)
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 21826; omega)
              · 
                by_cases h149 : i < 21827
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 21827; omega)
                · 
                  by_cases h150 : i < 21828
                  · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 21828; omega)
                  · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 21829; omega)
  · 
    by_cases h151 : i < 21904
    · 
      by_cases h152 : i < 21866
      · 
        by_cases h153 : i < 21847
        · 
          by_cases h154 : i < 21838
          · 
            by_cases h155 : i < 21833
            · 
              by_cases h156 : i < 21831
              · 
                by_cases h157 : i < 21830
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 21830; omega)
                · exact (by omega : 21830 = i) ▸ st_21830_ok
              · 
                by_cases h158 : i < 21832
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 21832; omega)
                · exact (by omega : 21832 = i) ▸ st_21832_ok
            · 
              by_cases h159 : i < 21835
              · 
                by_cases h160 : i < 21834
                · exact (by omega : 21833 = i) ▸ st_21833_ok
                · exact (by omega : 21834 = i) ▸ st_21834_ok
              · 
                by_cases h161 : i < 21836
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 21836; omega)
                · 
                  by_cases h162 : i < 21837
                  · exact (by omega : 21836 = i) ▸ st_21836_ok
                  · exact (by omega : 21837 = i) ▸ st_21837_ok
          · 
            by_cases h163 : i < 21842
            · 
              by_cases h164 : i < 21840
              · 
                by_cases h165 : i < 21839
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 21839; omega)
                · exact (by omega : 21839 = i) ▸ st_21839_ok
              · 
                by_cases h166 : i < 21841
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 21841; omega)
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 21842; omega)
            · 
              by_cases h167 : i < 21844
              · 
                by_cases h168 : i < 21843
                · exact (by omega : 21842 = i) ▸ st_21842_ok
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 21844; omega)
              · 
                by_cases h169 : i < 21845
                · exact (by omega : 21844 = i) ▸ st_21844_ok
                · 
                  by_cases h170 : i < 21846
                  · exact (by omega : 21845 = i) ▸ st_21845_ok
                  · exact (by omega : 21846 = i) ▸ st_21846_ok
        · 
          by_cases h171 : i < 21856
          · 
            by_cases h172 : i < 21851
            · 
              by_cases h173 : i < 21849
              · 
                by_cases h174 : i < 21848
                · exact (by omega : 21847 = i) ▸ st_21847_ok
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 21849; omega)
              · 
                by_cases h175 : i < 21850
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 21850; omega)
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 21851; omega)
            · 
              by_cases h176 : i < 21853
              · 
                by_cases h177 : i < 21852
                · exact (by omega : 21851 = i) ▸ st_21851_ok
                · exact (by omega : 21852 = i) ▸ st_21852_ok
              · 
                by_cases h178 : i < 21854
                · exact (by omega : 21853 = i) ▸ st_21853_ok
                · 
                  by_cases h179 : i < 21855
                  · exact (by omega : 21854 = i) ▸ st_21854_ok
                  · exact (by omega : 21855 = i) ▸ st_21855_ok
          · 
            by_cases h180 : i < 21861
            · 
              by_cases h181 : i < 21858
              · 
                by_cases h182 : i < 21857
                · exact (by omega : 21856 = i) ▸ st_21856_ok
                · exact (by omega : 21857 = i) ▸ st_21857_ok
              · 
                by_cases h183 : i < 21859
                · exact (by omega : 21858 = i) ▸ st_21858_ok
                · 
                  by_cases h184 : i < 21860
                  · exact (by omega : 21859 = i) ▸ st_21859_ok
                  · exact (by omega : 21860 = i) ▸ st_21860_ok
            · 
              by_cases h185 : i < 21863
              · 
                by_cases h186 : i < 21862
                · exact (by omega : 21861 = i) ▸ st_21861_ok
                · exact (by omega : 21862 = i) ▸ st_21862_ok
              · 
                by_cases h187 : i < 21864
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 21864; omega)
                · 
                  by_cases h188 : i < 21865
                  · exact (by omega : 21864 = i) ▸ st_21864_ok
                  · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 21866; omega)
      · 
        by_cases h189 : i < 21885
        · 
          by_cases h190 : i < 21875
          · 
            by_cases h191 : i < 21870
            · 
              by_cases h192 : i < 21868
              · 
                by_cases h193 : i < 21867
                · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 21867; omega)
                · exact (by omega : 21867 = i) ▸ st_21867_ok
              · 
                by_cases h194 : i < 21869
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 21869; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 21870; omega)
            · 
              by_cases h195 : i < 21872
              · 
                by_cases h196 : i < 21871
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 21871; omega)
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 21872; omega)
              · 
                by_cases h197 : i < 21873
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 21873; omega)
                · 
                  by_cases h198 : i < 21874
                  · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 21874; omega)
                  · exact (by omega : 21874 = i) ▸ st_21874_ok
          · 
            by_cases h199 : i < 21880
            · 
              by_cases h200 : i < 21877
              · 
                by_cases h201 : i < 21876
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 21876; omega)
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 21877; omega)
              · 
                by_cases h202 : i < 21878
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 21878; omega)
                · 
                  by_cases h203 : i < 21879
                  · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 21879; omega)
                  · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 21880; omega)
            · 
              by_cases h204 : i < 21882
              · 
                by_cases h205 : i < 21881
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 21881; omega)
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 21882; omega)
              · 
                by_cases h206 : i < 21883
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 21883; omega)
                · 
                  by_cases h207 : i < 21884
                  · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 21884; omega)
                  · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 21885; omega)
        · 
          by_cases h208 : i < 21894
          · 
            by_cases h209 : i < 21889
            · 
              by_cases h210 : i < 21887
              · 
                by_cases h211 : i < 21886
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 21886; omega)
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 21887; omega)
              · 
                by_cases h212 : i < 21888
                · exact (by omega : 21887 = i) ▸ st_21887_ok
                · exact (by omega : 21888 = i) ▸ st_21888_ok
            · 
              by_cases h213 : i < 21891
              · 
                by_cases h214 : i < 21890
                · exact (by omega : 21889 = i) ▸ st_21889_ok
                · exact (by omega : 21890 = i) ▸ st_21890_ok
              · 
                by_cases h215 : i < 21892
                · exact (by omega : 21891 = i) ▸ st_21891_ok
                · 
                  by_cases h216 : i < 21893
                  · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 21893; omega)
                  · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 21894; omega)
          · 
            by_cases h217 : i < 21899
            · 
              by_cases h218 : i < 21896
              · 
                by_cases h219 : i < 21895
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 21895; omega)
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 21896; omega)
              · 
                by_cases h220 : i < 21897
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 21897; omega)
                · 
                  by_cases h221 : i < 21898
                  · exact (by omega : 21897 = i) ▸ st_21897_ok
                  · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 21899; omega)
            · 
              by_cases h222 : i < 21901
              · 
                by_cases h223 : i < 21900
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 21900; omega)
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 21901; omega)
              · 
                by_cases h224 : i < 21902
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 21902; omega)
                · 
                  by_cases h225 : i < 21903
                  · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 21903; omega)
                  · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 21904; omega)
    · 
      by_cases h226 : i < 21945
      · 
        by_cases h227 : i < 21923
        · 
          by_cases h228 : i < 21913
          · 
            by_cases h229 : i < 21908
            · 
              by_cases h230 : i < 21906
              · 
                by_cases h231 : i < 21905
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 21905; omega)
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 21906; omega)
              · 
                by_cases h232 : i < 21907
                · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 21907; omega)
                · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 21908; omega)
            · 
              by_cases h233 : i < 21910
              · 
                by_cases h234 : i < 21909
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 21909; omega)
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 21910; omega)
              · 
                by_cases h235 : i < 21911
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 21911; omega)
                · 
                  by_cases h236 : i < 21912
                  · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 21912; omega)
                  · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 21913; omega)
          · 
            by_cases h237 : i < 21918
            · 
              by_cases h238 : i < 21915
              · 
                by_cases h239 : i < 21914
                · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 21914; omega)
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 21915; omega)
              · 
                by_cases h240 : i < 21916
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 21916; omega)
                · 
                  by_cases h241 : i < 21917
                  · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 21917; omega)
                  · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 21918; omega)
            · 
              by_cases h242 : i < 21920
              · 
                by_cases h243 : i < 21919
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 21919; omega)
                · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 21920; omega)
              · 
                by_cases h244 : i < 21921
                · exact nar_step_of_checkSlice sl207_ok i (by omega) (by change i < 21921; omega)
                · 
                  by_cases h245 : i < 21922
                  · exact nar_step_of_checkSlice sl208_ok i (by omega) (by change i < 21922; omega)
                  · exact nar_step_of_checkSlice sl209_ok i (by omega) (by change i < 21923; omega)
        · 
          by_cases h246 : i < 21933
          · 
            by_cases h247 : i < 21928
            · 
              by_cases h248 : i < 21925
              · 
                by_cases h249 : i < 21924
                · exact nar_step_of_checkSlice sl210_ok i (by omega) (by change i < 21924; omega)
                · exact nar_step_of_checkSlice sl211_ok i (by omega) (by change i < 21925; omega)
              · 
                by_cases h250 : i < 21926
                · exact nar_step_of_checkSlice sl212_ok i (by omega) (by change i < 21926; omega)
                · exact nar_step_of_checkSlice sl213_ok i (by omega) (by change i < 21928; omega)
            · 
              by_cases h251 : i < 21930
              · 
                by_cases h252 : i < 21929
                · exact nar_step_of_checkSlice sl214_ok i (by omega) (by change i < 21929; omega)
                · exact nar_step_of_checkSlice sl215_ok i (by omega) (by change i < 21930; omega)
              · 
                by_cases h253 : i < 21931
                · exact nar_step_of_checkSlice sl216_ok i (by omega) (by change i < 21931; omega)
                · 
                  by_cases h254 : i < 21932
                  · exact nar_step_of_checkSlice sl217_ok i (by omega) (by change i < 21932; omega)
                  · exact nar_step_of_checkSlice sl218_ok i (by omega) (by change i < 21933; omega)
          · 
            by_cases h255 : i < 21939
            · 
              by_cases h256 : i < 21935
              · 
                by_cases h257 : i < 21934
                · exact nar_step_of_checkSlice sl219_ok i (by omega) (by change i < 21934; omega)
                · exact nar_step_of_checkSlice sl220_ok i (by omega) (by change i < 21935; omega)
              · 
                by_cases h258 : i < 21937
                · exact nar_step_of_checkSlice sl221_ok i (by omega) (by change i < 21937; omega)
                · 
                  by_cases h259 : i < 21938
                  · exact nar_step_of_checkSlice sl222_ok i (by omega) (by change i < 21938; omega)
                  · exact nar_step_of_checkSlice sl223_ok i (by omega) (by change i < 21939; omega)
            · 
              by_cases h260 : i < 21941
              · 
                by_cases h261 : i < 21940
                · exact nar_step_of_checkSlice sl224_ok i (by omega) (by change i < 21940; omega)
                · exact nar_step_of_checkSlice sl225_ok i (by omega) (by change i < 21941; omega)
              · 
                by_cases h262 : i < 21943
                · exact nar_step_of_checkSlice sl226_ok i (by omega) (by change i < 21943; omega)
                · 
                  by_cases h263 : i < 21944
                  · exact nar_step_of_checkSlice sl227_ok i (by omega) (by change i < 21944; omega)
                  · exact nar_step_of_checkSlice sl228_ok i (by omega) (by change i < 21945; omega)
      · 
        by_cases h264 : i < 21965
        · 
          by_cases h265 : i < 21954
          · 
            by_cases h266 : i < 21949
            · 
              by_cases h267 : i < 21947
              · 
                by_cases h268 : i < 21946
                · exact nar_step_of_checkSlice sl229_ok i (by omega) (by change i < 21946; omega)
                · exact nar_step_of_checkSlice sl230_ok i (by omega) (by change i < 21947; omega)
              · 
                by_cases h269 : i < 21948
                · exact nar_step_of_checkSlice sl231_ok i (by omega) (by change i < 21948; omega)
                · exact nar_step_of_checkSlice sl232_ok i (by omega) (by change i < 21949; omega)
            · 
              by_cases h270 : i < 21951
              · 
                by_cases h271 : i < 21950
                · exact nar_step_of_checkSlice sl233_ok i (by omega) (by change i < 21950; omega)
                · exact nar_step_of_checkSlice sl234_ok i (by omega) (by change i < 21951; omega)
              · 
                by_cases h272 : i < 21952
                · exact nar_step_of_checkSlice sl235_ok i (by omega) (by change i < 21952; omega)
                · 
                  by_cases h273 : i < 21953
                  · exact nar_step_of_checkSlice sl236_ok i (by omega) (by change i < 21953; omega)
                  · exact nar_step_of_checkSlice sl237_ok i (by omega) (by change i < 21954; omega)
          · 
            by_cases h274 : i < 21959
            · 
              by_cases h275 : i < 21956
              · 
                by_cases h276 : i < 21955
                · exact nar_step_of_checkSlice sl238_ok i (by omega) (by change i < 21955; omega)
                · exact (by omega : 21955 = i) ▸ st_21955_ok
              · 
                by_cases h277 : i < 21957
                · exact nar_step_of_checkSlice sl239_ok i (by omega) (by change i < 21957; omega)
                · 
                  by_cases h278 : i < 21958
                  · exact nar_step_of_checkSlice sl240_ok i (by omega) (by change i < 21958; omega)
                  · exact nar_step_of_checkSlice sl241_ok i (by omega) (by change i < 21959; omega)
            · 
              by_cases h279 : i < 21961
              · 
                by_cases h280 : i < 21960
                · exact nar_step_of_checkSlice sl242_ok i (by omega) (by change i < 21960; omega)
                · exact nar_step_of_checkSlice sl243_ok i (by omega) (by change i < 21961; omega)
              · 
                by_cases h281 : i < 21963
                · exact nar_step_of_checkSlice sl244_ok i (by omega) (by change i < 21963; omega)
                · 
                  by_cases h282 : i < 21964
                  · exact nar_step_of_checkSlice sl245_ok i (by omega) (by change i < 21964; omega)
                  · exact nar_step_of_checkSlice sl246_ok i (by omega) (by change i < 21965; omega)
        · 
          by_cases h283 : i < 21976
          · 
            by_cases h284 : i < 21970
            · 
              by_cases h285 : i < 21967
              · 
                by_cases h286 : i < 21966
                · exact nar_step_of_checkSlice sl247_ok i (by omega) (by change i < 21966; omega)
                · exact nar_step_of_checkSlice sl248_ok i (by omega) (by change i < 21967; omega)
              · 
                by_cases h287 : i < 21968
                · exact nar_step_of_checkSlice sl249_ok i (by omega) (by change i < 21968; omega)
                · exact nar_step_of_checkSlice sl250_ok i (by omega) (by change i < 21970; omega)
            · 
              by_cases h288 : i < 21973
              · 
                by_cases h289 : i < 21972
                · exact nar_step_of_checkSlice sl251_ok i (by omega) (by change i < 21972; omega)
                · exact nar_step_of_checkSlice sl252_ok i (by omega) (by change i < 21973; omega)
              · 
                by_cases h290 : i < 21974
                · exact nar_step_of_checkSlice sl253_ok i (by omega) (by change i < 21974; omega)
                · 
                  by_cases h291 : i < 21975
                  · exact (by omega : 21974 = i) ▸ st_21974_ok
                  · exact (by omega : 21975 = i) ▸ st_21975_ok
          · 
            by_cases h292 : i < 21981
            · 
              by_cases h293 : i < 21978
              · 
                by_cases h294 : i < 21977
                · exact nar_step_of_checkSlice sl254_ok i (by omega) (by change i < 21977; omega)
                · exact nar_step_of_checkSlice sl255_ok i (by omega) (by change i < 21978; omega)
              · 
                by_cases h295 : i < 21979
                · exact nar_step_of_checkSlice sl256_ok i (by omega) (by change i < 21979; omega)
                · 
                  by_cases h296 : i < 21980
                  · exact nar_step_of_checkSlice sl257_ok i (by omega) (by change i < 21980; omega)
                  · exact nar_step_of_checkSlice sl258_ok i (by omega) (by change i < 21981; omega)
            · 
              by_cases h297 : i < 21984
              · 
                by_cases h298 : i < 21982
                · exact nar_step_of_checkSlice sl259_ok i (by omega) (by change i < 21982; omega)
                · exact nar_step_of_checkSlice sl260_ok i (by omega) (by change i < 21984; omega)
              · 
                by_cases h299 : i < 21985
                · exact nar_step_of_checkSlice sl261_ok i (by omega) (by change i < 21985; omega)
                · 
                  by_cases h300 : i < 21987
                  · exact nar_step_of_checkSlice sl262_ok i (by omega) (by change i < 21987; omega)
                  · exact nar_step_of_checkSlice sl263_ok i (by omega) (by change i < 21989; omega)

end NarP51

end XYXAvoid
