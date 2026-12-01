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
# Shared Narayana Library Verification Part 21 (states 10500..10999)
-/

@[expose] public section

namespace XYXAvoid

section NarP21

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4831 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DG 5 1) (DN (SW 9951 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 6743 0 1 2 0 [0,1,2,3,5,6,7,8,9])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 6909 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2310 0 2 1 0 [0,1,6,7,8]))))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 5 0))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 5) (DF 3) (DF 3) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10003 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 9953 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))))) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,8])) (DF 3) (DF 3) (DF 2)) (SB (SW 172 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl0_ok : checkNarSlice certNarTbl 10500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DL 6))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9954 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0)) (DG 4 0)))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 39 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 131 2 0 0 0 [5,4,7])) (DF 2) (DF 2) (DF 5) (DF 4) (DF 4) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10005 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 574 0 1 0 0 [0,1,2,4])) (DG 5 1)) (DL 6))) (BP 1 (BS 2 (BP 2 (DN (SW 6820 0 1 2 0 [0,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0)) (DG 4 0)))) (DL 0))) (DF 4) (SB (SW 869 0 2 0 0 [3,0,4,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 82 0 0 0 0 [3,0,1])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 4) (DF 4) (DF 2)) (SB (SW 1810 2 1 0 0 [4,5,7,6,0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl1_ok : checkNarSlice certNarTbl 10502 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10007 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 3697 0 1 2 0 [0,2,4,5,6,8,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 574 0 1 0 0 [0,1,2,4])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4890 0 1 2 0 [0,2,4,5,6,7,8,9])) (DN (SW 4891 0 1 2 0 [0,2,4,5,6,7,8,9]))) (BP 2 (DN (SW 9955 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4612 1 0 2 0 [4,3,5,2,1,7,9])) (DG 9 0))) (DG 4 0)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DR 6)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (SB (SW 1828 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 1895 0 2 0 0 [3,0,2,1,4,5,7,8])) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 4) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3317 2 0 1 0 [9,7,8,1,5,4]))) (BP 2 (DG 5 1) (DN (SW 9956 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 4962 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 4 0)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 8) (DF 2) (DF 2) (DF 5) (DF 4) (DF 4) (DF 2))
]
private theorem sl2_ok : checkNarSlice certNarTbl 10504 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10006 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3671 0 1 2 0 [0,2,4,5,6,7,8])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 4 0)))) (DL 0))) (SB (SW 179 2 0 0 0 [4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,8])) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1))) (DG 2 1)) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 9958 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2778 0 2 1 0 [0,1,3,2,7,8])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 55 2 0 0 0 [6,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 55 2 0 0 0 [6,7]))))) (DL 0)))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 10506 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DL 6)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9976 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DL 6)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DL 6)) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 1679 0 2 0 0 [0,3,1,4,5,6,8]))) (DL 5)) (BS 2 (BP 2 (DR 4) (DN (SW 607 0 2 0 0 [0,1,5,6]))) (DL 5))) (DL 0)))) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 2741 0 1 2 0 [0,2,5,6,8,9])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 9977 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 10045 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1895 0 2 0 0 [0,3,1,2,5,4,8,7])) (DG 8 0))) (BS 2 (DL 4) (BP 2 (DN (SW 1301 0 2 0 0 [0,3,1,5,4,7])) (DG 8 0)))) (DL 0)))) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl4_ok : checkNarSlice certNarTbl 10508 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 6743 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2310 0 2 1 0 [0,1,6,7,8])))) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 55 2 0 0 0 [5,7])))) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 55 2 0 0 0 [5,7]))))) (DL 0)))) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 3626 0 2 1 0 [0,1,3,2,7,9,5])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 9957 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 4963 0 1 2 0 [0,1,2,3,4,6,7,9])) (DG 3 1)))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 203 2 0 0 0 [5,5,4,7])) (DG 3 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (SB (SW 170 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 10510 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 888 0 1 0 0 [0,1,2,3,4])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 954 2 1 0 0 [6,6,9,8,5])) (DG 5 1)) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 82 0 0 0 0 [3,0,1])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9959 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9960 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0))))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2))
]
private theorem sl6_ok : checkNarSlice certNarTbl 10512 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2688 0 1 2 0 [0,1,2,4,5,6])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 954 2 1 0 0 [6,6,9,8,5])) (DG 5 1)) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 82 0 0 0 0 [3,0,1])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 744 2 1 0 0 [6,9,8,4])) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 9961 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4596 1 0 2 0 [4,3,5,2,1,7,9])) (DG 9 0)))))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 9962 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4597 1 0 2 0 [4,3,5,2,1,8,7]))))))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2))
]
private theorem sl7_ok : checkNarSlice certNarTbl 10515 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10008 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 9965 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 51 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10009 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (SB (SW 51 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 9968 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 3628 0 1 2 0 [0,1,2,3,5,6,7])) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (DG 7 1)) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1016 0 1 0 0 [0,6,1,7,3])) (DG 2 1))) (DR 6)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 10518 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9971 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 607 0 2 0 0 [0,1,6,7]))) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 39 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10010 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 9972 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,9,7,1])) (DG 5 1)) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 170 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl9_ok : checkNarSlice certNarTbl 10521 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10012 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 745 2 1 0 0 [6,9,8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 9974 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 4847 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DN (SW 9973 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4965 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 9 0))) (DG 2 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1))) (DR 6)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 170 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4846 0 1 2 0 [0,1,2,3,5,6,7,9]))) (BP 2 (DG 5 1) (DN (SW 4844 0 1 2 0 [0,1,2,3,4,5,7,9])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 3751 0 1 2 0 [0,1,2,3,5,6,7])))) (DG 2 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 82 0 0 0 0 [6,0,1])) (DG 2 1))) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 10523 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10011 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 9975 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 170 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10013 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 51 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10015 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 745 2 1 0 0 [6,9,8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 51 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 53 1 0 0 0 [7,4])) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10014 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (SB (SW 51 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl11_ok : checkNarSlice certNarTbl 10525 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DN (SW 885 0 1 0 0 [0,1,2,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,2,4,5])) (DN (SW 583 0 1 0 0 [0,2,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2556 2 1 0 0 [9,8,7,5,1])) (DN (SW 3685 1 2 0 0 [4,6,9,7,0,3,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2557 2 0 1 0 [9,7,8,1,5])) (DN (SW 927 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10078 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1280 0 2 0 0 [0,2,3,4,7,6]))) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1448 0 1 0 0 [0,7,3,2,8,5])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,8,6]))) (DG 2 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 10529 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9980 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1281 0 2 0 0 [0,2,3,4,7,6])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1448 0 1 0 0 [0,7,3,2,8,5])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10082 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 1057 0 2 0 0 [0,4,2,3,7])) (DF 2) (DF 2) (SB (SW 1364 0 2 0 0 [4,0,1,3,6,8])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9981 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1057 0 1 0 0 [0,7,3,2,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9983 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 9982 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [4,7,6])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 10531 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9984 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 5462 0 1 2 0 [0,2,3,4,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1364 0 1 0 0 [7,0,1,2,4,5])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9985 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 6752 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1057 0 1 0 0 [0,7,3,2,6])) (DF 3) (DF 3) (SB (SW 1364 0 1 0 0 [7,0,1,2,4,5])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9986 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 6753 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1281 0 1 0 0 [0,3,2,7,5,6])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1088 0 2 0 0 [4,3,5,8,7])) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 10535 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9988 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 6754 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 1 0 0 0 [3,7,5])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9990 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1130 1 0 0 0 [7,4,5,3,6])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1081 2 0 0 0 [5,4,7,6,3])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9991 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 6755 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1130 1 0 0 0 [7,4,5,3,6])) (DG 2 1)) (DG 2 0)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1058 0 2 0 0 [0,3,2,4,7])) (DF 2) (DF 2) (DF 2))
]
private theorem sl15_ok : checkNarSlice certNarTbl 10538 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9992 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2687 0 2 1 0 [0,1,3,9,8,4])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2139 2 1 0 0 [7,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 307 1 2 0 0 [4,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [4,7,6])) (DG 2 1)) (DL 7)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DL 5)) (DG 2 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9993 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2687 0 2 1 0 [0,1,3,9,8,4])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2732 0 1 2 0 [0,2,3,4,6,9])) (DG 3 1)) (BP 2 (DN (SW 4610 0 2 1 0 [1,3,2,7,9,8,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1282 0 2 0 0 [0,2,3,4,7,6])) (DG 3 1)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 1088 0 1 0 0 [7,2,8,5,6])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 0 0 0 0 [0,7,3])) (DG 2 1)) (DL 8)) (DG 3 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 10541 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9994 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 2139 1 2 0 0 [3,6,8,7])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2139 2 1 0 0 [6,3,5,4])) (DG 5 1)) (BP 2 (DN (SW 307 1 2 0 0 [3,6,8])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,2])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [3,7,5])) (DG 2 1)) (DL 7)) (DR 6)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9995 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DN (SW 3695 0 1 2 0 [0,2,4,5,6,7,8])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2687 0 1 2 0 [0,1,2,4,5,6])) (DG 5 1)) (BP 2 (DN (SW 3635 0 1 2 0 [0,1,2,4,5,6,7])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1254 0 1 0 0 [0,6,1,2,7,4])) (DG 2 1)) (DL 7)) (DR 6)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 2) (SB (SW 1058 0 2 0 0 [0,3,2,4,7])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,2])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 10543 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10016 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10047 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 6 0))) (DL 3))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 7)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3650 0 1 2 0 [0,1,2,3,6,8,9])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4272 2 1 0 0 [6,9,8,7,5,4,2])) (DG 2 1)) (DL 6))) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 80 0 0 0 0 [3,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 3) (DF 1) (DF 3)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 10017 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 10048 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DL 3))) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (DF 6) (DF 6) (DF 7) (DF 2)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (SB (SW 201 2 0 0 0 [4,4,5,7])) (DF 1) (DF 3) (DF 1) (DF 3))
]
private theorem sl18_ok : checkNarSlice certNarTbl 10545 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 8 1) (BP 2 (DN (SW 10018 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 10049 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 80 0 0 0 0 [3,0,1])) (DG 6 0))) (DG 1 0)) (DL 0)))) (DF 1) (DF 3) (DF 1) (DF 3)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 2) (DF 2) (DF 8) (DF 6) (DF 6) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DN (SW 10019 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6926 0 1 2 0 [0,1,2,3,5,6,7,8,9]))))) (DL 3))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 8 1) (BP 2 (DG 2 1) (DN (SW 10020 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 10050 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2))
]
private theorem sl19_ok : checkNarSlice certNarTbl 10548 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10022 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3123 1 2 0 0 [3,5,6,4,7,1])) (DG 2 1)) (DG 6 0)) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (SB (SW 84 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10024 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 724 1 2 0 0 [3,5,6,9]))) (BP 2 (DN (SW 10023 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4278 1 0 2 0 [3,5,4,6,1,7,9])) (DG 9 0))) (DG 1 1)) (DL 3))) (DL 0))) (DF 7) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 80 0 0 0 0 [7,0,2])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 6) (DF 7) (DF 2)) (SB (SW 172 2 0 0 0 [1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl20_ok : checkNarSlice certNarTbl 10551 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10025 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 3656 0 1 2 0 [0,1,2,3,5,8,9]))) (BP 2 (DN (SW 6792 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 9 0))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4280 1 0 2 0 [3,5,4,1,2,6,9])) (DG 9 0))) (DG 1 1)) (DL 3))) (DL 0))) (DF 6) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [7,3,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 6) (DF 6) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 172 2 0 0 0 [1,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 1071 2 1 0 0 [7,9,3,6,5]))) (BP 2 (DG 2 1) (DN (SW 4876 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4279 1 0 2 0 [3,5,4,6,1,7,8])))) (DG 1 1)) (DL 3))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 80 0 0 0 0 [7,0,2])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl21_ok : checkNarSlice certNarTbl 10553 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4878 0 1 2 0 [0,1,2,3,5,6,8,9]))) (BP 2 (DG 2 1) (DN (SW 4877 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4281 1 0 2 0 [3,5,4,1,6,8,7])))) (DG 1 1)) (DL 3))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [7,3,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10026 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (SB (SW 51 2 0 0 0 [1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10027 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 51 2 0 0 0 [1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl22_ok : checkNarSlice certNarTbl 10555 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10033 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 6 1)) (BP 2 (DN (SW 3664 0 2 1 0 [0,2,1,7,9,3,6])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4889 0 2 1 0 [0,2,1,7,9,3,6,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4888 0 1 2 0 [0,1,2,3,5,6,8,9])) (DN (SW 746 1 2 0 0 [3,5,6,9]))) (BP 2 (DN (SW 10028 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10051 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)))) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 80 0 0 0 0 [7,0,2])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 6) (DF 7) (DF 2)) (SB (SW 172 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (SB (SW 201 2 0 0 0 [4,4,5,7])) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 6 1)) (BP 2 (DG 2 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 744 1 2 0 0 [3,5,6,9]))) (BP 2 (DG 2 1) (DN (SW 10029 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6931 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 5 0)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 80 0 0 0 0 [7,0,2])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 6) (DF 3) (DF 3) (DF 1))
]
private theorem sl23_ok : checkNarSlice certNarTbl 10558 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DG 8 0))) (BS 2 (DG 8 1) (BP 2 (DG 2 1) (DG 8 0)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3665 0 1 2 0 [0,1,2,3,5,6,8]))) (BP 2 (DG 2 1) (DN (SW 10030 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6932 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 8) (DF 3) (DF 3) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 201 1 0 0 0 [7,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10034 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2706 0 1 2 0 [0,1,2,3,5,6])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 9 0) (DG 2 1))) (DG 5 0)))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (SB (SW 51 2 0 0 0 [1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 3) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10035 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (BS 2 (DG 8 1) (BP 2 (DG 9 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3666 0 1 2 0 [0,1,2,3,5,6,8])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 5 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 9 0) (DG 2 1))) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 1)) (SB (SW 51 2 0 0 0 [1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl24_ok : checkNarSlice certNarTbl 10560 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10036 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (SB (SW 51 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10032 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DN (SW 4912 0 2 1 0 [0,2,1,7,8,3,6,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2139 2 1 0 0 [7,3,6,4])) (DG 2 1)) (BP 2 (DN (SW 307 2 1 0 0 [7,3,6])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 105 0 0 0 0 [0,7,2])) (DG 1 1)) (BP 1 (DG 6 0) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,1])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 10563 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10281 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DR 4))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 176 2 0 0 0 [4,6,7])) (DG 6 0))) (DR 0))))) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (SB (SW 209 0 0 0 0 [7,0,7,1,3])) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 1545 2 1 0 0 [1,7,5,6,0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 9712 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (DG 3 0) (DR 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 1409 2 0 0 0 [5,4,6,0,2,1])) (DR 5))) (DR 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DG 3 0) (DR 2)) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 180 1 0 0 0 [0,2,0,3])) (DR 5))) (DR 2)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3142 1 0 2 0 [3,4,2,6,7,9])) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5626 1 0 2 0 [3,5,4,1,2,6,8,9])) (DG 9 0))) (DG 1 1)) (DL 3)) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [0,2,4])) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2))
]
private theorem sl26_ok : checkNarSlice certNarTbl 10565 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 3013 0 2 1 0 [0,3,2,9,8,4]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 9) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (SB (SW 1146 0 2 0 0 [4,0,1,5,6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3013 0 2 1 0 [0,3,2,9,8,4]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (SB (SW 198 2 0 0 0 [5,6,6,8])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10296 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 10568 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 3013 2 0 1 0 [6,7,8,1,2,3]))) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10296 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))))))) (SB (SW 198 2 0 0 0 [4,5,5,8])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10297 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4143 0 2 1 0 [0,3,2,9,8,4,5]))) (DG 3 0))))))) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 10572 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10296 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10297 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 3013 1 2 0 0 [3,6,4,9,8,0]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10296 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DF 7) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7)) (SB (SW 198 1 0 0 0 [0,2,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3))
]
private theorem sl29_ok : checkNarSlice certNarTbl 10577 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10543 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5]))))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 5) (DF 3) (DF 2)) (SB (SW 42 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DN (SW 10543 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])) (DG 5 1)))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 5) (DF 3) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10544 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5]))))))))) (SB (SW 42 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DN (SW 10544 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)))))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])) (DG 5 1)))))))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 5) (DF 4) (DF 2))
]
private theorem sl30_ok : checkNarSlice certNarTbl 10582 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10543 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])))) (BS 2 (DG 5 0) (DG 5 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 10543 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10544 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])))) (BS 2 (DG 5 0) (DG 5 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DR 5) (DN (SW 1058 0 2 0 0 [0,3,2,4,7]))))) (BP 0 (DR 0) (DG 2 0))))) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl31_ok : checkNarSlice certNarTbl 10586 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 10544 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4496 2 0 1 0 [6,9,7,8,1,2,5])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DN (SW 1058 0 2 0 0 [0,3,2,4,7])) (DR 4)))) (BP 0 (DR 0) (DG 2 0))))) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 7171 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DR 6))) (DG 4 0)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0))))) (SB (SW 49 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 6) (SB (SW 163 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 49 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5121 0 1 2 0 [0,1,2,3,4,5,6,9])) (DR 6)))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 49 2 0 0 0 [4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (SB (SW 163 0 0 0 0 [0,6,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 49 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl32_ok : checkNarSlice certNarTbl 10589 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10529 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 1878 0 2 0 0 [0,1,2,3,4,5,7,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10293 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 336 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (SB (SW 131 0 0 0 0 [4,0,1])) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [4,0,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10294 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1798 0 1 0 0 [0,1,3,2,7,5,6])) (DG 6 0)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 10592 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10295 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1791 0 1 0 0 [0,6,1,2,7,4,5])) (DG 5 0)) (DG 2 0))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10296 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10297 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10290 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (DN (SW 463 0 2 0 0 [1,3,8]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 131 0 0 0 0 [7,0,1])) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 10298 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 10596 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10299 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 465 0 2 0 0 [1,3,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 91 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 9) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10300 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1795 1 0 0 0 [4,7,6,5,0,1,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10302 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 209 0 0 0 0 [0,0,7,1,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10301 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 1463 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 209 0 0 0 0 [0,0,7,1,3]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 10601 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10303 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1799 0 1 0 0 [0,1,3,2,7,5,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10304 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1792 0 1 0 0 [0,6,1,2,3,7,5]))) (DG 2 0))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10297 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1545 1 0 0 0 [7,4,5,3,6,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10305 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1545 1 0 0 0 [7,4,5,3,6,1]))) (DG 2 0))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl36_ok : checkNarSlice certNarTbl 10605 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10291 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1417 1 0 0 0 [4,7,5,0,1,3])) (DG 6 0)))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10292 1 0 2 0 [3,4,5,0,2,1,6,8,7,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1395 1 0 0 0 [7,3,0,6,2,1])) (DG 5 0)))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10306 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1800 0 1 0 0 [0,1,3,2,4,7,5]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10307 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))) (DL 0))) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1426 0 1 0 0 [0,6,1,2,3,7]))))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 10609 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10308 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (DG 6 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1801 0 1 0 0 [0,1,3,2,7,5,6])) (DG 6 0)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10309 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1793 0 1 0 0 [0,6,1,2,7,4,5])) (DG 5 0)) (DG 2 0))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10310 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,7,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 2 0 0 0 [6,5,7]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 10613 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10311 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1802 0 2 0 0 [0,1,2,3,4,7,6]))) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1467 0 1 0 0 [0,3,2,4,8,6])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,8,6]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10311 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1802 0 2 0 0 [0,1,2,3,4,7,6]))) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,8,6]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10312 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [3,7,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 10616 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10313 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1794 0 1 0 0 [0,6,1,2,7,4,5]))) (DG 2 0))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 1478 2 0 0 0 [4,7,6,3,1,2])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10313 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1794 0 1 0 0 [0,6,1,2,7,4,5]))) (DG 2 0))) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 159 2 0 0 0 [5,4,7]))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10314 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10315 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7762 0 2 1 0 [0,2,1,7,8,9,3,6,5])) (DN (SW 1092 1 2 0 0 [3,5,6,7,9]))))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1))
]
private theorem sl40_ok : checkNarSlice certNarTbl 10619 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10315 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1092 1 2 0 0 [3,5,6,7,9])) (DG 2 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1785 1 0 0 0 [3,5,6,0,7,1,2])) (DN (SW 51 1 0 0 0 [3,6]))))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10316 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1797 0 1 0 0 [0,7,2,1,3,4,6]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1796 0 2 0 0 [0,3,1,2,5,4,7]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1114 1 2 0 0 [3,5,6,7,9])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 1325 0 2 0 0 [3,0,2,4,6,7])) (DG 2 1)))) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 53 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 10622 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10320 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2418 0 2 1 0 [0,3,2,7,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10321 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4157 0 1 2 0 [0,2,5,6,7,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 5) (DF 2) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7776 0 1 2 0 [0,1,2,3,4,5,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3043 0 1 2 0 [0,2,5,6,7,8]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 8) (DF 2) (DF 5) (DF 2) (DF 8) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 10625 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10322 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4157 0 1 2 0 [0,2,4,5,6,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 830 1 2 0 0 [0,2,4,7,5])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 6) (DF 6) (DF 5)) (SB (SW 39 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 10323 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 3043 0 1 2 0 [0,2,4,5,6,8]))))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 8) (DF 2) (DF 4) (DF 2) (DF 8) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10324 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10325 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 10628 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10326 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10327 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10331 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10328 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 7790 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (SB (SW 131 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10331 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1054 0 1 0 0 [7,3,2,8,6]))) (DG 2 0))) (DL 0)))) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 10632 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 10329 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10330 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 10332 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10333 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 10335 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10336 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl45_ok : checkNarSlice certNarTbl 10637 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10337 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1442 0 1 0 0 [0,3,2,7,5,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1546 1 2 0 0 [0,3,2,4,1,7]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10339 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 10340 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10341 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1443 0 1 0 0 [0,3,2,7,5,6])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1532 1 2 0 0 [0,3,2,4,1,7]))) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl46_ok : checkNarSlice certNarTbl 10643 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10342 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 163 1 0 0 0 [0,1,2])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10344 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 3 0) (BP 2 (DN (SW 7806 0 2 1 0 [0,1,3,2,7,9,8,4,6])) (DG 9 0)))))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10345 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 131 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 10346 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 7807 0 2 1 0 [0,1,3,2,7,9,8,4,6]))))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 10647 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 10347 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 10348 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 10349 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0)))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10350 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10360 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5))
]
private theorem sl48_ok : checkNarSlice certNarTbl 10651 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 10351 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 7821 0 1 2 0 [0,1,2,3,5,6,7,8,9]))))))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10352 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (SB (SW 131 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 10353 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 4 0)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 10360 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DN (SW 1749 0 2 0 0 [3,0,2,5,4,8,7])) (DG 8 0)))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5))
]
private theorem sl49_ok : checkNarSlice certNarTbl 10655 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 10354 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))))) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 10355 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10356 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10357 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1458 1 2 0 0 [1,0,3,4,7,5]))) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1069 0 1 0 0 [0,6,1,3,7]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl50_ok : checkNarSlice certNarTbl 10659 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10358 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1418 1 2 0 0 [1,0,3,4,7,5]))) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1399 1 0 0 0 [7,3,4,0,6,1])) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 10359 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 203 1 0 0 0 [1,1,0,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10361 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 1 0 0 0 [4,7,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 159 0 0 0 0 [0,4,2]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 159 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 10663 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10362 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1444 0 2 0 0 [0,2,3,4,7,6]))) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1470 0 1 0 0 [0,7,3,2,8,5])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1573 2 1 0 0 [1,7,5,6,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10362 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1444 0 2 0 0 [0,2,3,4,7,6]))) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 9) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 159 0 0 0 0 [0,7,3]))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1573 2 1 0 0 [1,7,5,6,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 10666 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10363 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1445 0 2 0 0 [0,2,3,4,7,6])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1437 1 2 0 0 [2,0,4,1,7,5])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1470 0 1 0 0 [0,7,3,2,8,5])) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10364 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1071 0 2 0 0 [0,1,6,7,9])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4270 2 1 0 0 [6,9,8,7,4,3,2])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 722 2 1 0 0 [6,9,8,4])) (DG 5 1)) (DL 6))) (DG 2 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 237 1 2 0 0 [0,2,4])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl53_ok : checkNarSlice certNarTbl 10668 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1)) (DF 5) (DF 7) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0))) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1)) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10319 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 7) (DF 0) (DF 1)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7987 0 1 2 0 [0,1,2,3,5,6,7,8,9]))) (DG 5 0))))) (BP 0 (DR 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl54_ok : checkNarSlice certNarTbl 10671 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10592 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1878 0 2 0 0 [0,1,2,3,4,5,7,6])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 0 0 0 0 [0,7])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 5 0) (DR 1))) (DR 0)) (DL 2))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10594 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 722 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 84 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 5) (SB (SW 688 0 2 0 0 [0,2,3,7])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 10677 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10154 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DN (SW 724 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 5614 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 722 0 1 0 0 [0,1,2,5])) (DG 9 0)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 237 1 0 0 0 [7,5,0])) (DG 6 0)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 7) (DF 3)) (SB (SW 172 2 0 0 0 [5,6,7])) (DF 2) (DF 2) (DF 5) (SB (SW 1301 0 2 0 0 [4,0,2,5,6,8])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10595 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 51 2 0 0 0 [5,8])) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 10679 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10137 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 2566 1 0 2 0 [4,3,5,1,9]))) (BP 2 (DN (SW 5615 0 1 2 0 [0,1,2,4,5,6,7,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 722 0 1 0 0 [0,1,2,4])) (DG 9 0)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 237 1 0 0 0 [7,4,0])) (DG 5 0)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 6) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 172 2 0 0 0 [4,5,7])) (DF 2) (DF 2) (DF 4) (SB (SW 1301 0 2 0 0 [3,0,2,4,5,8])) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10596 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 51 2 0 0 0 [4,8])) (DF 2) (DF 2) (DF 4) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10597 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10598 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 10681 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10148 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DN (SW 724 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 5619 0 1 2 0 [0,1,2,3,4,6,7,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 163 1 0 0 0 [7,4,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10184 2 0 1 0 [7,8,9,0,3,1,2,4,6,5])) (DN (SW 3127 0 1 2 0 [0,1,2,3,4,8]))) (BP 2 (DN (SW 10599 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 5620 0 1 2 0 [0,1,2,3,4,5,6,8])))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [7,0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 10685 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10601 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 724 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 4611 2 0 1 0 [9,7,8,3,1,2,5])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 9) (SB (SW 688 0 1 0 0 [0,3,2,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [7,0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 9) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10150 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DN (SW 724 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 5634 0 1 2 0 [0,2,3,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 7) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 247 1 0 0 0 [7,5,0])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4602 2 1 0 0 [9,8,7,6,5,2,1]))) (BP 2 (DG 3 1) (DN (SW 954 0 2 0 0 [0,0,1,3,7])))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [7,0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 10687 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10602 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10603 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 10600 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10604 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10605 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 10690 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10135 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 3933 2 0 1 0 [6,9,7,0,1,2,3]))) (BP 2 (DN (SW 5621 0 1 2 0 [0,1,2,3,5,6,7,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [6,0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10606 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10607 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10136 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 2463 0 1 2 0 [0,2,4,5,9]))) (BP 2 (DN (SW 4611 2 1 0 0 [9,8,7,5,4,3,1])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 0 0 0 0 [6,0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl61_ok : checkNarSlice certNarTbl 10694 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10608 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10180 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 6 1)) (BP 2 (DN (SW 2867 1 2 0 0 [4,6,7,8,9,0])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 3141 0 2 1 0 [0,3,2,7,9,8])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 10161 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DN (SW 724 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 8018 0 1 2 0 [0,1,2,3,4,5,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5623 0 2 1 0 [0,1,3,2,7,9,5,6])) (DG 9 0))))) (DR 0)) (DL 0))) (DF 6) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 169 1 0 0 0 [7,4,6])) (DG 6 0))) (DR 0)) (DL 0)))) (DF 3) (DF 7) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [5,5,6,8])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 10698 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10182 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 6 1)) (BP 2 (DN (SW 3328 2 0 1 0 [9,7,8,1,6,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 724 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4383 1 2 0 0 [4,5,6,9,7,2,1])) (DN (SW 724 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 5624 0 2 1 0 [0,1,3,7,9,8,4,5])) (DG 9 0))) (DG 5 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DR 0)) (DL 0)))) (DF 2) (DF 4) (DF 2)) (DF 6) (SB (SW 1301 0 1 0 0 [7,0,3,8,4,5])) (DF 3) (DF 3) (SB (SW 201 1 0 0 0 [8,8,4,5])) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1071 2 0 0 0 [7,9,0,3,1]))) (BP 2 (DG 3 1) (DN (SW 8019 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 4282 0 2 1 0 [0,1,3,2,7,8,6])))))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 169 1 0 0 0 [7,4,6])) (DG 6 0))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 10700 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 1 2 0 0 [4,5,6,9]))) (BP 2 (DG 3 1) (DN (SW 954 0 2 0 0 [0,0,1,3,7])))) (DG 5 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (SB (SW 201 1 0 0 0 [8,8,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10185 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 10609 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,8])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10173 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (BP 2 (DN (SW 10158 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 724 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 1 2 0 0 [4,5,6,9])) (DG 3 1)) (BP 2 (DN (SW 5622 0 1 2 0 [0,1,2,3,4,5,7,9])) (DG 3 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 203 2 0 0 0 [5,5,4,7])) (DG 3 1))) (DR 0)) (DL 0)))) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 10702 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10175 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 1 2 0 0 [4,5,6,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,7])) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10613 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2569 1 0 2 0 [5,4,6,1,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,8])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 10705 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10145 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 5 1)) (BP 2 (DN (SW 2867 1 2 0 0 [3,5,6,8,9,0])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3142 0 1 2 0 [0,2,5,6,8,9])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 10139 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DN (SW 5222 2 0 1 0 [6,9,7,0,1,2,3,5]))) (BP 2 (DN (SW 8020 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5626 0 1 2 0 [0,1,2,4,5,6,7,9])) (DG 9 0))))) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 91 0 0 0 0 [6,0,1])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5527 2 0 1 0 [6,9,7,0,1,2,3,5]))) (BP 2 (DG 5 1) (DN (SW 8021 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4284 0 1 2 0 [0,1,2,5,6,7,8])))))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 91 0 0 0 0 [6,0,1])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 10707 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10186 1 0 2 0 [3,4,5,0,2,1,6,8,7,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 10610 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,8])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10146 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 5 1)) (BP 2 (DN (SW 3328 2 0 1 0 [9,7,8,1,5,4])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 724 0 1 0 0 [0,1,2,4])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3328 1 0 2 0 [4,3,5,1,8,9])) (DN (SW 3329 1 0 2 0 [4,3,5,2,1,9]))) (BP 2 (DN (SW 5624 0 1 2 0 [0,1,2,3,4,5,6,9])) (DG 9 0))) (DG 4 0))) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DR 0)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 1301 0 2 0 0 [3,0,2,4,5,8])) (DF 2) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 2) (DF 4) (DF 2))
]
private theorem sl67_ok : checkNarSlice certNarTbl 10709 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3316 2 0 1 0 [9,7,8,1,5,4]))) (BP 2 (DG 5 1) (DN (SW 5625 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 4 0))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10614 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2569 1 0 2 0 [4,3,5,1,8])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,8])) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10615 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10611 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10617 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 10711 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10141 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 5 1)) (BP 2 (DN (SW 745 2 1 0 0 [6,9,8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10138 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DN (SW 3934 2 0 1 0 [6,9,7,0,1,2,5]))) (BP 2 (DN (SW 4283 0 1 2 0 [0,1,2,5,6,7,9])) (DG 9 0))) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 91 0 0 0 0 [6,0,1])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10618 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10612 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10142 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DG 5 1)) (BP 2 (DN (SW 745 2 1 0 0 [6,9,8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 53 1 0 0 0 [7,4])) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl69_ok : checkNarSlice certNarTbl 10715 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10620 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10144 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 6 1)) (BP 2 (DN (SW 2343 1 2 0 0 [3,6,7,9,0])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 2901 1 2 0 0 [3,5,6,7,9,0])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 7712 2 0 1 0 [7,9,8,0,2,1,3,6,5])) (DN (SW 746 1 2 0 0 [3,5,6,9]))) (BP 2 (DN (SW 10621 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DR 0)) (DL 0))) (DF 6) (DF 7) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 163 0 0 0 0 [7,0,2])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (SB (SW 201 2 0 0 0 [4,4,5,7])) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 6 1)) (BP 2 (DG 2 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 2 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 744 1 2 0 0 [3,5,6,9]))) (BP 2 (DG 2 1) (DN (SW 10622 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (DR 0)) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 163 0 0 0 0 [7,0,2])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (DF 3) (DF 1))
]
private theorem sl70_ok : checkNarSlice certNarTbl 10718 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10140 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3140 0 1 2 0 [0,1,2,3,5,6])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 1) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10149 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (BS 2 (DG 8 1) (BP 2 (DG 9 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4292 0 1 2 0 [0,1,2,3,5,6,8])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 6 0) (DG 2 1)) (BP 2 (DG 7 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10623 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 10721 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8470 2 1 0 0 [7,9,8,6,5,0,3,2,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8467 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 1823 1 0 0 0 [4,7,6,5,0,1,3])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [5,1,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 5854 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 4427 0 1 2 0 [0,1,2,3,6,7,9])) (DG 3 1))))) (DG 1 0)))) (DF 3) (SB (SW 1829 0 1 0 0 [0,1,3,2,4,7,5])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 170 2 0 0 0 [5,1,7])) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 10724 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 5876 0 2 1 0 [0,1,3,2,7,9,8,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 51 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 170 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3267 2 1 0 0 [6,9,8,7,4,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1245 1 2 0 0 [1,0,3,4,7,5]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3301 2 1 0 0 [6,9,8,7,4,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1246 1 2 0 0 [1,0,3,4,7,5]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3267 2 1 0 0 [6,9,8,7,3,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1510 2 1 0 0 [4,7,5,6,2,1]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl73_ok : checkNarSlice certNarTbl 10727 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3301 2 1 0 0 [6,9,8,7,3,1]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1576 2 1 0 0 [4,7,5,6,2,1]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5424 0 1 2 0 [0,1,2,3,4,6,7,9]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (DF 0) (SB (SW 1130 2 1 0 0 [4,5,7,6,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 6760 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 1282 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 8305 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 1356 1 2 0 0 [0,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 8445 0 1 2 0 [0,1,2,3,4,6,7,8,9]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 1913 1 2 0 0 [0,1,2,3,4,6,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl74_ok : checkNarSlice certNarTbl 10731 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8470 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 8471 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DG 9 0))))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 1823 1 2 0 0 [1,0,2,3,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 170 0 0 0 0 [0,6,1])) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8470 0 1 2 0 [0,1,2,3,5,6,7,8,9])) (DG 9 0))) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 1828 2 1 0 0 [4,7,5,6,0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 9) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 170 0 0 0 0 [0,6,1])) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4429 0 2 1 0 [0,1,6,7,9,8,4])) (DG 9 0))))) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 1829 2 1 0 0 [4,7,5,6,1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 170 0 0 0 0 [0,6,1])) (DF 5))
]
private theorem sl75_ok : checkNarSlice certNarTbl 10736 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5857 2 1 0 0 [6,9,8,7,5,4,3,1])) (DG 9 0))) (DG 2 1))) (DR 0)))) (DF 0) (SB (SW 179 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 170 0 0 0 0 [0,6,1])) (DF 5)) (DF 2) (SB (SW 51 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10904 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1454 1 0 0 0 [7,5,4,0,1,3])) (DF 3)) (DF 5) (SB (SW 42 0 0 0 0 [4,1])) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 42 0 0 0 0 [4,1])) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [5,1,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10905 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1810 1 0 0 0 [7,5,6,4,0,1,3])) (DF 3)) (DF 2) (SB (SW 42 0 0 0 0 [4,1])) (DF 2) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [5,1,7])) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 10739 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8477 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8521 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 9 0))))) (DG 1 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1823 1 0 0 0 [4,7,6,5,0,1,3])) (DF 3)) (DF 2) (SB (SW 1507 0 2 0 0 [4,1,2,3,8,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 2 0 0 0 [5,1,7])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 8477 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 9 0))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1828 0 2 0 0 [0,1,2,3,4,7,6])) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 8521 0 1 2 0 [0,1,2,3,4,5,6,8,9])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1865 0 1 0 0 [7,3,1,2,8,6,5])) (DG 5 0))) (DG 1 0))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 54 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 2 0 0 0 [5,6])) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 10742 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 8479 0 1 2 0 [0,1,2,3,4,5,6,8,9])))) (DG 5 0))) (DG 1 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1829 0 2 0 0 [0,1,2,3,5,4,6])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 5854 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 2)) (DF 3) (SB (SW 172 0 0 0 0 [0,7,1])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8471 2 1 0 0 [7,9,8,6,5,0,3,2,1])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 1548 0 2 0 0 [4,2,1,3,5,8])) (DG 3 1))) (DG 1 0))))) (DF 2)) (DF 3) (SB (SW 54 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 54 1 0 0 0 [2,3])) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 10745 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10740 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 5734 2 1 0 0 [7,9,8,5,4,0,3,1])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10741 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 8211 2 1 0 0 [7,9,8,6,5,4,0,3,1]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8208 0 1 2 0 [0,1,2,3,4,5,6,7,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 3189 0 1 2 0 [0,1,2,3,7,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))))) (BP 1 (DG 5 0) (DG 5 0)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 9) (DF 3)) (SB (SW 1507 0 2 0 0 [0,2,1,3,7,8])) (DF 5) (SB (SW 71 0 0 0 0 [0,4,1])) (DF 2) (DF 5) (DF 2) (DF 5) (SB (SW 49 0 0 0 0 [4,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 10748 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 5734 2 1 0 0 [7,9,8,5,4,0,3,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8211 2 1 0 0 [7,9,8,6,5,4,0,3,1])) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,7,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,7,9])) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1454 1 0 0 0 [7,5,4,0,1,3])) (DN (SW 1810 1 0 0 0 [7,5,6,4,0,1,3]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3]))) (BP 1 (DG 5 0) (DG 5 0))))))) (DF 3)) (DF 8) (DF 5) (DF 6) (DF 2) (DF 5) (DF 2) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 10749 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8208 2 1 0 0 [6,9,8,7,5,4,3,0,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3189 2 1 0 0 [6,9,8,7,0,1])) (DG 5 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1092 2 0 0 0 [6,9,7,0,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1092 2 0 0 0 [6,9,7,0,1])) (DG 5 1)))) (BP 1 (DG 4 0) (DG 4 0)))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 170 0 0 0 0 [0,6,1]))) (BP 1 (DG 4 0) (DG 4 0))))))) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 8) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10741 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 8211 2 1 0 0 [7,9,8,6,5,4,0,3,1])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3189 0 1 2 0 [0,1,2,3,7,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9])))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 9) (DF 3)) (DF 2) (DF 2) (SB (SW 49 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 10750 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 8211 2 1 0 0 [7,9,8,6,5,4,0,3,1])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,7,9])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1810 1 0 0 0 [7,5,6,4,0,1,3])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))))))) (DF 3)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5]))))))))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5]))))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 9) (DF 9) (DF 3) (DF 3) (DF 9) (DF 9) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 10752 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 8215 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 1939 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 9) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 10755 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8215 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1939 0 1 0 0 [0,7,1,3,2,4,5,6]))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 10758 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8215 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 1939 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,7,1])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 51 0 0 0 0 [0,3]))))))))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 51 0 0 0 0 [0,3]))))))))) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 10761 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 9) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9))
]
private theorem sl86_ok : checkNarSlice certNarTbl 10763 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 170 0 0 0 0 [0,6,1]))))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2))
]
private theorem sl87_ok : checkNarSlice certNarTbl 10766 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 170 0 0 0 0 [0,6,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10736 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5750 1 0 2 0 [4,5,6,0,1,3,7,9])) (DN (SW 5751 1 0 2 0 [4,5,6,0,2,1,3,9])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 9) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1853 0 2 0 0 [0,4,2,3,6,5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 10769 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10746 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10737 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10739 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9])))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 10771 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10736 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 5751 1 0 2 0 [4,5,6,0,2,1,3,9])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,7,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,7,9])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1823 1 0 0 0 [4,7,6,5,0,1,3])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 55 2 0 0 0 [6,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 10772 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 10746 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10739 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 10773 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10739 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,7,9])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 2 0 0 [0,1,3,7,9])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3])))))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 10744 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 10747 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5735 0 1 2 0 [0,1,2,3,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 10774 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10745 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 10738 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8181 2 1 0 0 [7,9,8,4,5,0,3,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DG 3 1)))))))) (DF 3) (SB (SW 1844 0 1 0 0 [0,7,1,3,2,5,6])) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5750 1 0 2 0 [4,5,6,0,1,3,7,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 9)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1957 0 2 0 0 [0,4,1,2,3,6,5,8,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 10776 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10737 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 1958 0 2 0 0 [0,3,1,2,5,4,6,8,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5))
]
private theorem sl94_ok : checkNarSlice certNarTbl 10778 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1]))) (DG 5 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 1959 0 2 0 0 [0,3,1,2,5,4,6,8,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9))
]
private theorem sl95_ok : checkNarSlice certNarTbl 10780 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1])) (DN (SW 4412 2 0 1 0 [6,9,7,8,1,3,5]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5]))))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 1956 2 0 0 0 [4,4,8,7,6,0,3,1,2])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 10781 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4])) (DG 5 1))))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1092 2 0 0 0 [6,9,7,0,1])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1092 2 0 0 0 [6,9,7,0,1])) (DG 5 1)))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 170 0 0 0 0 [0,6,1])))))))) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl97_ok : checkNarSlice certNarTbl 10782 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 170 0 0 0 0 [0,6,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl98_ok : checkNarSlice certNarTbl 10784 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10739 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 179 2 0 0 0 [4,7,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 51 1 0 0 0 [4,6])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 10747 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 1092 0 1 0 0 [0,1,2,4,5])))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 54 2 0 0 0 [5,7])))))))) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 10786 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 10738 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1829 0 2 0 0 [0,1,2,3,5,4,6])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DG 3 1))))))) (DF 2)) (DF 3) (SB (SW 55 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8181 1 0 2 0 [3,4,5,0,1,6,8,7,9])) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 1092 2 0 0 0 [6,9,7,0,1])) (DG 5 1))) (DG 2 1)))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DG 2 1))))))) (DF 5)) (DF 2) (SB (SW 55 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1957 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 10788 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8215 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 1957 0 1 0 0 [0,7,1,3,2,4,8,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,7,1]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 51 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 10791 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 51 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1853 2 0 0 0 [5,4,7,6,0,3,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 6) (DF 5) (DF 9) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1958 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6))
]
private theorem sl102_ok : checkNarSlice certNarTbl 10793 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 170 0 0 0 0 [0,6,1]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1956 2 0 0 0 [4,4,8,7,6,0,3,1,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1959 0 2 0 0 [0,3,1,2,5,4,6,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4))
]
private theorem sl103_ok : checkNarSlice certNarTbl 10796 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 170 0 0 0 0 [0,6,1]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4))
]
private theorem sl104_ok : checkNarSlice certNarTbl 10799 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1]))))) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 1958 0 2 0 0 [0,3,1,2,5,4,6,8,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1])))) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 51 0 0 0 0 [0,2]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5))
]
private theorem sl105_ok : checkNarSlice certNarTbl 10801 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1])) (DN (SW 4412 2 0 1 0 [6,9,7,8,1,3,5]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 1956 2 0 0 0 [4,4,8,7,6,0,3,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7]))) (DL 4)) (BS 2 (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5]))) (DG 2 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 10802 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10724 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5751 1 2 0 0 [3,5,4,6,8,9,7,1]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 1959 0 2 0 0 [0,3,1,2,5,4,6,8,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1])))) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 51 0 0 0 0 [0,2]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5))
]
private theorem sl107_ok : checkNarSlice certNarTbl 10803 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 1092 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 170 0 0 0 0 [0,6,1])) (DN (SW 170 0 0 0 0 [0,6,1]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7]))) (DL 4)) (BS 2 (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 10805 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10746 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10737 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10727 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1]))) (DL 4)) (BS 2 (BP 2 (DR 4) (DN (SW 51 0 0 0 0 [0,2]))) (DL 4))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (DL 7) (BP 2 (DG 2 1) (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5750 0 1 2 0 [0,1,2,3,5,6,7,9]))))))))) (DF 7) (DF 7) (DF 2) (DF 2) (DF 7) (DF 7) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1948 1 2 0 0 [2,0,4,3,5,6,8,7])) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5750 0 1 2 0 [0,1,2,3,5,6,7,9]))) (DG 2 0))))))) (DF 7) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 2) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1960 1 2 0 0 [2,0,4,3,5,6,1,8,7])) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl109_ok : checkNarSlice certNarTbl 10806 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10742 2 0 1 0 [6,9,7,8,0,2,1,3,4,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5750 0 2 1 0 [0,2,1,6,9,8,3,5]))) (DG 2 0))))))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1950 1 2 0 0 [2,4,3,5,1,7,8,6])) (DF 0)) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 9)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10742 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DN (SW 8215 2 1 0 0 [6,9,8,7,3,5,4,0,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5750 0 2 1 0 [0,2,1,6,9,8,3,5])) (DN (SW 4412 2 1 0 0 [6,9,8,7,5,0,2]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DN (SW 172 1 0 0 0 [3,7,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 51 0 0 0 0 [0,2]))))))))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1896 2 1 0 0 [1,1,8,6,7,2,4,3])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5750 0 1 2 0 [0,1,2,3,5,6,7,9]))) (DG 2 0))) (DG 1 0))))) (DF 7) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1868 1 2 0 0 [2,0,4,3,5,8,7])) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5))
]
private theorem sl110_ok : checkNarSlice certNarTbl 10809 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10742 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DN (SW 8215 2 1 0 0 [6,9,8,7,3,5,4,0,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5750 0 2 1 0 [0,2,1,6,9,8,3,5])) (DN (SW 4412 2 1 0 0 [6,9,8,7,5,0,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 172 1 0 0 0 [3,7,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1688 2 1 0 0 [1,1,8,6,7,4,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DL 7) (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7) (DF 7)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 9 0)) (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 9) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 10812 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 1948 0 1 0 0 [0,7,1,3,2,4,5,6]))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 9) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 1823 1 0 0 0 [4,7,6,5,0,1,3]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 10816 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5]))) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 1948 0 1 0 0 [0,7,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,7,1]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,7,1]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6]))))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9))
]
private theorem sl113_ok : checkNarSlice certNarTbl 10821 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1]))))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10725 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 10825 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5750 1 0 2 0 [4,5,6,0,1,3,7,9])) (DN (SW 5751 1 0 2 0 [4,5,6,0,2,1,3,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DN (SW 1823 1 0 0 0 [4,7,6,5,0,1,3])) (DN (SW 51 1 0 0 0 [4,6]))))))))) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 1949 0 2 0 0 [0,4,1,2,3,5,8,7])) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10746 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10727 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6]))))))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 10829 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10725 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10725 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10725 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4))
]
private theorem sl116_ok : checkNarSlice certNarTbl 10831 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1960 0 2 0 0 [0,4,1,2,3,6,5,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 9) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1823 1 0 0 0 [4,7,6,5,0,1,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1949 0 2 0 0 [0,4,1,2,3,5,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 1960 0 1 0 0 [0,7,1,3,2,4,8,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,7,1]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 10834 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,7,1]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6]))) (DG 2 0))))))) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0))))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1896 2 0 0 0 [4,4,8,7,6,0,1,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 10838 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 1950 0 2 0 0 [0,1,2,5,4,6,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4))
]
private theorem sl119_ok : checkNarSlice certNarTbl 10841 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10724 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5751 2 0 1 0 [7,8,9,0,3,1,2,5]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 1949 0 1 0 0 [0,7,1,3,2,8,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1823 2 0 0 0 [5,4,7,6,0,1,2])) (DN (SW 51 2 0 0 0 [5,7]))) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 10844 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10746 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10737 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10727 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1828 0 2 0 0 [0,1,2,3,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6]))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 10845 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DN (SW 8215 2 0 1 0 [6,9,7,8,0,1,2,3,5]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1])) (DN (SW 4412 2 0 1 0 [6,9,7,8,1,3,5]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 1896 2 0 0 0 [4,4,8,7,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7]))) (DL 4))))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 51 1 0 0 0 [3,5]))) (DG 2 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10742 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5750 1 2 0 0 [3,5,4,6,9,7,0,1]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (SB (SW 1950 0 2 0 0 [0,1,2,5,4,6,8,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1]))) (DL 4))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9))
]
private theorem sl122_ok : checkNarSlice certNarTbl 10846 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10725 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 9) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 5832 2 1 0 0 [6,9,8,7,5,4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10725 2 0 1 0 [6,9,7,8,0,1,2,5,3,4])) (DN (SW 4413 2 0 1 0 [6,9,7,8,1,5,4]))) (DG 5 0))) (DG 2 0))))) (DF 5) (DF 5) (DF 9) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,6,1])) (DN (SW 172 0 0 0 0 [0,6,1]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 2 0 0 0 [5,7]))) (DL 4))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 10848 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10743 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10725 2 0 1 0 [6,9,7,8,0,1,2,5,3,4]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 172 0 0 0 0 [0,3,1]))) (DL 4))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DN (SW 10724 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8215 1 2 0 0 [3,5,6,4,7,9,8,0,1])) (DN (SW 1092 1 2 0 0 [3,5,6,7,9]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DN (SW 1823 0 1 0 0 [0,7,2,1,3,5,6])) (DN (SW 51 1 0 0 0 [3,6]))))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 5) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DF 7) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 9)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5))
]
private theorem sl124_ok : checkNarSlice certNarTbl 10850 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DN (SW 10724 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1823 0 1 0 0 [0,7,2,1,3,5,6]))) (DG 1 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10742 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DN (SW 8215 2 1 0 0 [6,9,8,7,3,5,4,0,2]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 172 1 0 0 0 [3,7,5]))) (DG 1 0))))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 10853 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10742 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DN (SW 8215 2 1 0 0 [6,9,8,7,3,5,4,0,2]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 10724 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DN (SW 1092 2 1 0 0 [6,9,8,3,5]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1823 0 2 0 0 [0,3,1,2,4,7,6])) (DN (SW 51 2 0 0 0 [4,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 172 1 0 0 0 [3,7,5])) (DN (SW 170 1 0 0 0 [3,7,5]))) (DG 1 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10906 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1212 0 1 0 0 [0,3,1,2,7,5])) (DG 5 0)) (DG 2 0)) (DG 1 0))))) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1643 2 1 0 0 [1,1,7,6,0,2,3])) (DG 7 0))) (DG 3 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 5) (SB (SW 42 0 0 0 0 [4,1])) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 42 0 0 0 0 [4,1])) (DF 5))
]
private theorem sl126_ok : checkNarSlice certNarTbl 10855 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DL 7) (BP 2 (DN (SW 10907 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 8521 0 2 1 0 [0,1,3,2,7,9,8,5,6])) (DG 9 0))))) (DG 1 0)))) (DF 3) (DF 9) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1102 1 0 0 0 [7,6,5,3,1])) (DG 6 0))) (DG 1 0))))) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 2) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 1951 1 2 0 0 [2,0,3,4,5,1,6,7])) (DG 7 0))) (DG 3 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 0)) (DF 2) (SB (SW 1507 0 2 0 0 [4,1,2,3,8,7])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 207 0 0 0 0 [0,4,1,2])) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 9 0)) (BP 2 (DN (SW 10908 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 7 0) (DG 7 0)) (BP 2 (DN (SW 176 2 0 0 0 [4,6,7])) (DG 6 0))) (DG 1 0))))) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (SB (SW 207 0 0 0 0 [0,7,1,3])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1545 2 1 0 0 [1,7,5,6,0,3])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 10285 1 2 0 0 [3,5,4,6,8,9,7,0,2,1])) (DR 6))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)) (DF 0) (SB (SW 201 1 0 0 0 [1,1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 201 1 0 0 0 [3,3,7,5])) (DF 5))
]
private theorem sl127_ok : checkNarSlice certNarTbl 10857 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 8501 0 1 2 0 [0,1,2,4,5,6,7,8,9])) (DR 6))) (DG 4 0))) (DR 0)))) (DF 0) (SB (SW 1799 2 1 0 0 [4,7,5,6,0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 1529 0 1 0 0 [0,6,2,7,4,5])) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 5876 2 1 0 0 [6,9,8,7,5,4,3,1])) (DR 6))) (DG 2 1))) (DR 0)))) (DF 0) (SB (SW 179 1 0 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (SB (SW 179 1 0 0 0 [7,4,5])) (DF 5)) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 7) (DN (SW 2348 0 2 1 0 [0,7,9,8,4]))) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9]))) (DG 3 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9]))) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (SB (SW 105 2 0 0 0 [5,6,8])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 10860 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,7,9,8,4])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9])) (DG 3 1)) (DG 3 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 159 2 0 0 0 [5,6,8])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 10863 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 10178 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,4]))))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 2348 2 0 1 0 [6,0,1,2,5]))) (BP 2 (DR 6) (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9]))))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))))))) (SB (SW 185 0 0 0 0 [3,0,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1531 2 1 0 0 [4,5,7,6,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1186 0 1 0 0 [6,0,1,7,3,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6))
]
private theorem sl130_ok : checkNarSlice certNarTbl 10864 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10178 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 5 1)))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2348 2 0 1 0 [6,0,1,2,5])) (DG 5 1)) (BP 2 (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3])) (DN (SW 2491 2 0 1 0 [6,7,1,3,5]))) (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)))))))) (SB (SW 185 0 0 0 0 [3,0,2,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1111 1 2 0 0 [1,2,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (SB (SW 199 0 0 0 0 [0,6,6,1])) (DF 5) (DF 6) (DF 6))
]
private theorem sl131_ok : checkNarSlice certNarTbl 10865 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,4]))) (DG 5 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))) (DG 5 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9]))) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))))))) (SB (SW 105 2 0 0 0 [4,5,8])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1632 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 5 1)) (DG 5 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)) (DG 5 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0))))))) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1633 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9))
]
private theorem sl132_ok : checkNarSlice certNarTbl 10866 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 2348 0 2 1 0 [0,7,9,8,4]))) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9]))) (DG 3 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 746 0 1 0 0 [0,1,2,5]))) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (DG 5 0)))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7)) (DF 5) (SB (SW 1960 0 2 0 0 [4,0,2,1,3,5,6,7,8])) (DF 5) (DF 2) (SB (SW 105 2 0 0 0 [5,6,8])) (DF 2) (DF 5) (DF 5)) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,7,9,8,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 1 2 0 [0,1,2,5,6,7,9])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0)) (DG 5 0)))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 5) (SB (SW 1949 0 2 0 0 [4,0,2,1,3,6,7,8])) (DF 5) (DF 2) (SB (SW 159 2 0 0 0 [5,6,8])) (DF 2) (DF 5) (DF 5)) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 10868 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10178 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,4])))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 2 0 1 0 [6,0,1,2,5]))) (BP 2 (DR 6) (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])))) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2491 1 0 2 0 [3,4,1,6,8]))))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))))))))) (DF 3) (DF 3) (DF 3) (DF 2) (SB (SW 199 0 0 0 0 [0,3,3,1])) (DF 2) (DF 3) (DF 3)) (SB (SW 1791 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1635 0 1 0 0 [6,0,1,2,7,3,5])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5))
]
private theorem sl134_ok : checkNarSlice certNarTbl 10870 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10178 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 2 0 1 0 [6,0,1,2,5])) (DG 5 1)) (BP 2 (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2491 1 0 2 0 [3,4,1,6,8])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3])) (DN (SW 2491 2 0 1 0 [6,7,1,3,5]))) (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)))))))) (DF 3) (DF 3) (DF 3) (DF 2) (SB (SW 201 2 0 0 0 [4,4,5,8])) (DF 2) (DF 3) (DF 3)) (SB (SW 1545 2 1 0 0 [4,5,7,6,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 199 0 0 0 0 [0,6,6,1])) (DF 5) (DF 6) (DF 5))
]
private theorem sl135_ok : checkNarSlice certNarTbl 10871 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,4]))) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))) (DG 5 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9]))) (DG 5 0)) (BS 2 (BP 2 (DR 6) (DN (SW 2491 1 0 2 0 [3,4,1,6,8]))) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))) (DG 5 0))))))) (DF 3) (DF 3) (DF 3) (DF 2) (SB (SW 105 2 0 0 0 [4,5,8])) (DF 2) (DF 3) (DF 3)) (SB (SW 1793 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6))
]
private theorem sl136_ok : checkNarSlice certNarTbl 10872 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 2491 1 0 2 0 [3,4,1,6,8])) (DG 5 1)) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)) (DG 5 0))))))) (DF 3) (DF 3) (DF 3) (DF 2) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 2) (DF 3) (DF 3)) (SB (SW 1794 1 2 0 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 9) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3) (DF 3) (DF 9)) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 10873 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,2,3,4,5,9])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10771 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 9 0)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5)) (SB (SW 159 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3])) (DN (SW 2491 2 0 1 0 [6,7,1,3,5]))) (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (SB (SW 1123 2 1 0 0 [4,5,7,6,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (SB (SW 199 0 0 0 0 [0,6,6,1])) (DF 5) (DF 6) (DF 6))
]
private theorem sl138_ok : checkNarSlice certNarTbl 10875 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (SB (SW 1110 2 1 0 0 [4,5,7,6,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1636 0 1 0 0 [6,0,1,2,7,3,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)) (DG 5 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (SB (SW 778 1 2 0 0 [1,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))) (DG 5 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (SB (SW 1130 2 1 0 0 [4,5,7,6,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl139_ok : checkNarSlice certNarTbl 10878 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 10156 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 4 0)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (DG 2 0))))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5)) (DF 4) (DF 2) (DF 4) (DF 2) (DF 8) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9)) (SB (SW 159 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3])) (DN (SW 2491 2 0 1 0 [6,7,1,3,5]))) (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2])) (DG 8 0)))))))) (SB (SW 1546 2 1 0 0 [4,5,7,6,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 199 0 0 0 0 [0,6,6,1])) (DF 5) (DF 6) (DF 5))
]
private theorem sl140_ok : checkNarSlice certNarTbl 10881 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2]))))))))) (SB (SW 1532 2 1 0 0 [4,5,7,6,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1637 0 1 0 0 [6,0,1,2,7,3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2])) (DG 8 0)) (DL 4))))))) (SB (SW 1573 2 1 0 0 [4,5,7,6,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9))
]
private theorem sl141_ok : checkNarSlice certNarTbl 10884 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))) (DG 5 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DR 4) (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2]))) (DL 4))))))) (SB (SW 1437 1 2 0 0 [0,1,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 5122 0 1 2 0 [0,1,2,3,4,5,6,9]))))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl142_ok : checkNarSlice certNarTbl 10886 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10178 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 2 1)) (BP 2 (DN (SW 2348 1 2 0 0 [3,7,9,8,1])) (DG 2 1)))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2348 0 1 2 0 [0,3,5,6,8])) (DG 2 1)) (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10162 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) (DG 6 1)) (BP 2 (DN (SW 3088 1 2 0 0 [3,6,4,7,9,0])) (DG 6 1)))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5780 1 0 2 0 [3,5,4,6,0,2,8,9])) (DN (SW 746 1 2 0 0 [3,5,6,9]))) (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)))))))) (DF 7) (DF 7) (DF 7) (DF 2) (TR (D (BS 0 (DL 7) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 6 0)) (BP 1 (DG 1 1) (DN (SW 169 0 0 0 0 [7,0,2])))))))) (DF 2) (DF 7) (DF 7)) (SB (SW 185 1 0 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1644 0 2 0 0 [3,0,1,2,4,5,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl143_ok : checkNarSlice certNarTbl 10888 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 7) (DN (SW 2348 1 2 0 0 [3,7,9,8,1]))) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3088 1 2 0 0 [3,6,4,7,9,0]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))))))) (DF 7) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7)) (SB (SW 105 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2348 1 2 0 0 [3,7,9,8,1])) (DG 2 1)) (DG 2 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3088 1 2 0 0 [3,6,4,7,9,0])) (DG 6 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0))))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (SB (SW 159 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 159 2 0 0 0 [4,5,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl144_ok : checkNarSlice certNarTbl 10889 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10178 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DG 2 1)) (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2348 2 1 0 0 [6,3,5,4,2])) (DG 2 1)) (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10162 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])) (DG 8 0)) (BP 2 (DN (SW 5780 2 0 1 0 [6,9,7,8,0,1,4,5])) (DG 8 0))) (BS 2 (DG 8 1) (BP 2 (DN (SW 746 2 1 0 0 [6,9,8,5])) (DG 8 0)))) (BP 1 (BS 2 (BP 2 (DN (SW 3088 2 1 0 0 [6,8,7,3,5,0])) (DN (SW 2491 2 1 0 0 [6,8,5,0,2]))) (BP 2 (DN (SW 10770 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DG 9 0))) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 169 0 0 0 0 [3,0,1])) (DG 6 0))))))) (DF 1) (DF 3) (DF 3)) (SB (SW 209 1 0 0 0 [0,0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 2) (SB (SW 201 1 0 0 0 [7,7,3,5])) (DF 2) (DF 6) (DF 6))
]
private theorem sl145_ok : checkNarSlice certNarTbl 10891 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,4]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5780 2 0 1 0 [6,9,7,8,0,1,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 746 2 1 0 0 [6,9,8,5]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10770 2 0 1 0 [6,9,7,8,0,2,1,3,4,5]))) (DG 2 0)) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 169 0 0 0 0 [3,0,1]))) (DG 2 0)))))) (DF 1) (DF 3) (DF 3)) (SB (SW 105 2 0 0 0 [1,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 2348 1 2 0 0 [3,7,9,8,1]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3088 1 2 0 0 [3,6,4,7,9,0]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2491 1 2 0 0 [3,6,9,0,1]))) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0)) (DG 5 0)))))) (DF 7) (DF 2) (DF 7) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7)) (SB (SW 105 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 1) (DF 3) (DF 3))
]
private theorem sl146_ok : checkNarSlice certNarTbl 10892 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5780 2 0 1 0 [6,9,7,8,0,1,4,5])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 746 2 1 0 0 [6,9,8,5])) (DG 8 0)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10770 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DG 9 0)) (DG 2 0)) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 169 0 0 0 0 [3,0,1])) (DG 6 0)) (DG 2 0)))))) (DF 1) (DF 3) (DF 3)) (SB (SW 159 2 0 0 0 [1,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 1 2 0 0 [3,7,9,8,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3088 1 2 0 0 [3,6,4,7,9,0])) (DG 6 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2491 1 2 0 0 [3,6,9,0,1])) (DG 6 1)) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0)) (DG 5 0)))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (SB (SW 159 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [4,5,7])) (DF 1) (DF 3) (DF 3))
]
private theorem sl147_ok : checkNarSlice certNarTbl 10894 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 7) (DN (SW 3202 2 0 1 0 [7,9,8,1,3,6]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4393 0 1 2 0 [0,1,3,5,6,7,9]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 7) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7)) (SB (SW 42 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 3202 2 0 1 0 [7,9,8,1,3,6]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4393 0 1 2 0 [0,1,3,5,6,7,9]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3206 0 1 2 0 [0,1,3,5,6,9]))) (DG 2 0))))))) (DF 6) (DF 2) (DF 7) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9]))) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0))))) (DF 7) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2) (DF 2) (DF 7)) (SB (SW 105 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3))
]
private theorem sl148_ok : checkNarSlice certNarTbl 10896 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (SB (SW 159 2 0 0 0 [1,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10770 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DG 9 0)) (DG 2 0))) (DG 1 0))))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3)) (SB (SW 159 2 0 0 0 [1,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2864 0 1 2 0 [0,1,2,4,5,9])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DG 9 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 9)) (SB (SW 159 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl149_ok : checkNarSlice certNarTbl 10899 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,9])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [5,6,8,9])) (DR 7)) (BP 2 (DN (SW 1118 0 2 0 0 [0,1,3,7,9])) (DR 7))) (DG 5 0)) (DG 2 0)) (DR 0)))) (DF 3) (SB (SW 903 1 0 0 0 [7,5,4,0,3])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [7,5])) (DG 5 0)) (DG 2 0)) (DR 0))))) (DF 3) (DF 7) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 5) (DF 5)) (DF 0) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 1118 0 2 0 0 [0,1,3,7,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)))) (DF 3) (SB (SW 1464 1 0 0 0 [7,6,5,4,3,1])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 9) (DF 3)) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 10902 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,9])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [5,6,8,9])) (DG 9 0)) (BP 2 (DN (SW 1118 0 2 0 0 [0,1,3,7,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (SB (SW 1284 1 0 0 0 [7,5,4,0,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [7,5])) (DG 5 0)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 9) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 5) (DF 5)) (DF 1) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 1118 0 2 0 0 [0,1,3,7,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)))) (DF 3) (SB (SW 1464 1 0 0 0 [7,6,5,4,3,1])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 9) (DF 3)) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 175 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 10904 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,9])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 1 2 0 0 [5,6,8,9])) (DG 9 0)) (BP 2 (DN (SW 1118 0 2 0 0 [0,1,3,7,9])) (DG 9 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)))) (DF 3) (SB (SW 1212 0 1 0 0 [0,3,1,2,7,5])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 44 1 0 0 0 [7,5])) (DG 5 0)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 9) (DF 3)) (DF 0) (SB (SW 1643 2 1 0 0 [1,1,7,6,0,2,3])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 44 1 0 0 0 [0,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1))) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 5) (DF 5))
]
private theorem sl152_ok : checkNarSlice certNarTbl 10906 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,9])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,9])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 764 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3257 0 1 2 0 [0,1,2,3,5,6])) (DG 9 0)) (BP 2 (DN (SW 1118 0 2 0 0 [0,1,3,7,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 1118 0 2 0 0 [0,1,3,7,9])) (DG 9 0))))) (DG 1 0)))) (DF 3) (SB (SW 1102 1 0 0 0 [7,6,5,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 1 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 66 0 0 0 0 [1,3])) (DG 6 0))) (DG 1 0))))) (DF 3) (DF 9) (DF 3)) (DF 2) (SB (SW 176 0 0 0 0 [4,2,1])) (DF 2) (DF 2) (SB (SW 1842 0 2 0 0 [4,0,1,3,5,6,8])) (DF 2) (SB (SW 1865 0 2 0 0 [4,2,1,3,5,7,8])) (DF 2)) (DF 0) (SB (SW 1951 1 2 0 0 [2,0,3,4,5,1,6,7])) (DF 0) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,6])) (DF 0) (DF 1) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 10907 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [9,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [9,6])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 9 0)) (BP 2 (DN (SW 1118 0 1 0 0 [0,1,2,4,5])) (DG 9 0))) (DG 5 0))) (DG 1 0)))) (DF 2) (SB (SW 176 2 0 0 0 [4,6,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 50 2 0 0 0 [4,7])) (DR 4))) (DG 1 0))))) (DF 2) (DF 5) (DF 2)) (DF 3) (SB (SW 176 0 0 0 0 [7,3,1])) (DF 3) (DF 3) (SB (SW 1842 0 1 0 0 [7,0,1,2,8,4,5])) (DF 3) (DF 9) (DF 3)) (DF 0) (SB (SW 176 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (SB (SW 1862 2 1 0 0 [1,1,5,6,0,0,4])) (DF 0) (DF 1) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 10908 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3015 2 1 0 0 [6,8,7,4,3,2])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 461 1 0 0 0 [4,3,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 408 0 1 0 0 [0,2,4]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 0) (SB (SW 1572 2 1 0 0 [4,7,5,6,2,1])) (DF 0) (DF 0) (SB (SW 46 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 10725 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,9,4,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3) (DF 3) (DF 9)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl155_ok : checkNarSlice certNarTbl 10909 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5750 1 0 2 0 [4,5,6,0,1,3,7,9])) (DN (SW 5751 1 0 2 0 [4,5,6,0,2,1,3,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1823 1 0 0 0 [4,7,6,5,0,1,3])) (DN (SW 51 1 0 0 0 [4,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1947 0 2 0 0 [0,4,1,2,3,5,8,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 10911 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10724 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5751 2 0 1 0 [7,8,9,0,3,1,2,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8215 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))))))) (DF 3) (DF 3) (SB (SW 1853 0 1 0 0 [0,7,3,2,4,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1861 0 1 0 0 [7,0,1,2,8,4,5]))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 10912 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10737 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10727 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1861 0 1 0 0 [7,0,1,2,8,4,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 10913 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 10743 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10737 2 1 0 0 [7,9,8,6,5,4,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10746 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DN (SW 10727 0 2 1 0 [0,1,3,2,7,9,8,4,6,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,9])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4413 0 2 1 0 [0,1,3,2,9,4,5])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1828 0 1 0 0 [0,1,3,2,7,5,6])) (DN (SW 179 1 0 0 0 [7,5,6])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3]))))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 10914 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10742 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10724 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8215 0 2 1 0 [0,1,3,2,7,9,8,4,5])) (DN (SW 1092 0 2 0 0 [0,1,3,7,9]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1823 1 0 0 0 [4,7,6,5,0,1,3]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 51 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1947 0 2 0 0 [0,4,1,2,3,5,8,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10725 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 172 0 0 0 0 [0,7,1]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 51 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 10915 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10742 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5750 2 0 1 0 [7,8,9,0,1,2,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10724 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 5751 2 0 1 0 [7,8,9,0,3,1,2,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8215 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (SB (SW 1947 0 1 0 0 [0,7,1,3,2,8,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1823 2 0 0 0 [5,4,7,6,0,1,2])) (DN (SW 51 2 0 0 0 [5,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 10917 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10743 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DN (SW 10746 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 10737 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DN (SW 10727 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 2 1 0 [0,1,3,2,7,9,8,5])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,9]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1092 0 1 0 0 [0,1,2,4,5])) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1828 0 2 0 0 [0,1,2,3,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 51 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 51 0 0 0 0 [0,3])) (DN (SW 51 0 0 0 0 [0,3]))) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 10918 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 10742 1 0 2 0 [3,5,4,6,0,1,2,7,8,9])) (DN (SW 10724 1 0 2 0 [3,5,4,6,0,1,2,7,8,9]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 5750 0 1 2 0 [0,1,2,3,5,6,7,9])) (DN (SW 5751 0 1 2 0 [0,1,2,3,4,5,6,9]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1823 0 1 0 0 [0,7,2,1,3,5,6]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 1 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1867 1 2 0 0 [2,0,4,3,5,8,7])) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5))
]
private theorem sl163_ok : checkNarSlice certNarTbl 10919 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10742 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DN (SW 8215 2 1 0 0 [6,9,8,7,3,5,4,0,2]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 10724 2 0 1 0 [6,9,7,8,0,2,1,3,4,5])) (DN (SW 1092 2 1 0 0 [6,9,8,3,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5750 0 2 1 0 [0,2,1,6,9,8,3,5])) (DN (SW 4412 2 1 0 0 [6,9,8,7,5,0,2]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5751 0 2 1 0 [0,2,1,6,7,9,8,5])) (DN (SW 1092 2 1 0 0 [6,9,8,3,5]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DN (SW 1823 0 2 0 0 [0,3,1,2,4,7,6])) (DN (SW 51 2 0 0 0 [4,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 51 0 0 0 0 [0,1])) (DN (SW 51 0 0 0 0 [0,1]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 9) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 172 1 0 0 0 [3,7,5])) (DN (SW 170 1 0 0 0 [3,7,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 51 0 0 0 0 [0,2])) (DN (SW 51 0 0 0 0 [0,2]))) (DG 1 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1687 2 1 0 0 [1,1,8,6,7,4,3])) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 10920 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 9 0) (DG 3 1)) (BP 2 (DN (SW 5873 0 1 2 0 [0,1,2,3,5,7,8,9])) (DG 3 1))) (DR 4))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 2)) (DF 3) (SB (SW 201 0 0 0 0 [0,0,7,3])) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4376 1 2 0 0 [3,5,6,4,7,8,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 10776 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])) (DG 9 0))) (DG 5 0))) (DR 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1822 1 2 0 0 [0,2,4,5,1,6,8])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 10788 1 2 0 0 [3,5,6,4,7,9,8,0,1,2])))) (DG 5 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1824 1 2 0 0 [0,2,4,5,1,6,8])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 10789 1 0 2 0 [3,5,4,0,1,2,6,8,7,9])))) (DG 5 0))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1489 2 1 0 0 [1,5,8,7,2,4])) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl165_ok : checkNarSlice certNarTbl 10921 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10153 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 3889 0 2 1 0 [0,3,7,9,8,4,5])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3935 0 2 1 0 [0,1,3,7,8,4,5])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5770 0 1 2 0 [0,1,2,3,5,6,8,9])) (DN (SW 746 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 10748 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (BS 2 (DG 6 0) (BP 2 (DN (SW 4612 0 1 2 0 [1,2,3,4,5,8,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (BP 1 (DN (SW 830 1 0 0 0 [7,5,0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 7) (DF 3)) (SB (SW 172 0 0 0 0 [4,0,2])) (DF 5) (DF 5) (DF 2) (SB (SW 1861 0 2 0 0 [0,4,2,3,6,5,7])) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 10925 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,9]))) (BP 2 (DG 3 1) (DN (SW 10749 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 5774 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 2 0)) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (BP 1 (DN (SW 830 1 0 0 0 [7,5,0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 8) (DF 5) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10152 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3195 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 51 2 0 0 0 [5,8])) (DF 5) (DF 5) (DF 2) (DF 8) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 10926 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 7 0)) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4185 2 0 1 0 [6,7,0,1,2,5,4]))) (BP 2 (DG 5 1) (DN (SW 10750 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4596 2 1 0 0 [9,8,7,5,4,2,1]))))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 8) (DF 4) (DF 4) (DF 2) (DF 8) (DF 2) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10155 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4307 2 0 1 0 [6,7,0,1,2,5,4])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (SB (SW 51 2 0 0 0 [4,8])) (DF 4) (DF 4) (DF 2) (DF 8) (DF 2) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DN (SW 4612 0 1 2 0 [1,2,3,4,5,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 10928 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 10751 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0)))) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3)) (SB (SW 1844 0 2 0 0 [4,0,2,1,3,7,8])) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [4,4,0,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 10752 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (DG 2 0)) (DG 1 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10147 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2862 0 2 1 0 [0,3,7,9,8,5])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4371 2 1 0 0 [7,9,8,5,4,3,1])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4383 0 2 1 0 [0,1,3,9,8,4,5])) (DN (SW 746 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 6242 0 1 2 0 [1,2,3,4,5,6,8,9])) (DG 9 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (BP 1 (DN (SW 858 1 0 0 0 [7,5,0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 0))))) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 10931 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10143 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2505 0 1 2 0 [0,1,2,3,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10151 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4308 2 0 1 0 [6,7,0,1,2,5,4])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl170_ok : checkNarSlice certNarTbl 10934 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10178 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 10162 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 1 2 0 [0,4,5,6,8])) (DG 3 1)) (BP 2 (DN (SW 2860 0 1 2 0 [0,2,3,4,5,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2902 0 1 2 0 [0,1,2,5,7,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 1 0 2 0 [4,0,1,3,9])) (DG 6 1)) (BP 2 (DN (SW 5780 0 2 1 0 [0,1,3,2,7,9,6,5])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2860 2 0 1 0 [7,8,9,0,1,4])) (DN (SW 4376 0 1 2 0 [0,1,2,3,4,6,8]))) (BP 2 (DN (SW 10770 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DN (SW 10776 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 169 2 0 0 0 [4,5,7])) (DR 4))) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 10936 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10169 0 2 1 0 [0,1,3,2,7,8,9,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 10159 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 1 2 0 0 [4,5,6,9])) (DG 3 1)) (BP 2 (DN (SW 2863 0 1 2 0 [0,2,4,5,6,7])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3936 0 1 2 0 [0,1,2,5,6,7,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 5464 1 2 0 0 [4,5,6,7,9,0,2,1])) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DN (SW 10775 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 203 2 0 0 0 [5,5,4,7])) (DG 3 1))) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 10937 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10179 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2854 0 2 1 0 [0,1,3,2,9,8])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 1 2 0 [0,4,5,6,7])) (DG 3 1)) (BP 2 (DN (SW 2864 0 2 1 0 [0,3,2,7,9,5])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2900 0 1 2 0 [0,1,2,3,5,9])) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 1 0 2 0 [4,0,1,3,8])) (DG 6 1)) (BP 2 (DN (SW 4126 1 2 0 0 [4,5,6,8,9,0,2])) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DN (SW 746 0 1 0 0 [0,1,2,5])) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4384 0 2 1 0 [0,1,3,9,8,4,5])) (DN (SW 746 0 2 0 0 [0,1,3,9]))) (BP 2 (DN (SW 10771 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 9 0))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DG 1 0))))) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 1861 0 1 0 0 [0,7,3,2,4,8,6])) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl173_ok : checkNarSlice certNarTbl 10938 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,9]))) (BP 2 (DG 3 1) (DN (SW 10772 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 10788 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])))))) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 169 1 0 0 0 [7,4,6])) (DG 6 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,9]))) (BP 2 (DG 3 1) (DN (SW 10773 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (SB (SW 201 0 0 0 0 [7,7,0,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 10939 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 6 1)) (BP 2 (DG 3 1) (DG 6 1))) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 744 0 2 0 0 [0,1,3,9]))) (BP 2 (DG 3 1) (DN (SW 10774 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 5 0))) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 3 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,5])) (DG 5 0))) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10170 0 2 1 0 [0,1,3,2,7,9,8,4,5,6])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10279 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2349 1 0 2 0 [4,0,1,3,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3196 0 1 2 0 [0,1,2,3,4,6])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1))))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,8])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl175_ok : checkNarSlice certNarTbl 10941 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10172 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 745 1 2 0 0 [4,5,6,8])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,7])) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10171 0 2 1 0 [0,1,3,2,7,9,8,4,6,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2344 0 2 1 0 [0,3,7,8,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2508 0 1 2 0 [0,1,2,3,6])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (BS 2 (DG 6 0) (BP 2 (DG 9 0) (DG 3 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2510 0 2 1 0 [0,3,8,4,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [5,8])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 10943 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 7 0)) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3073 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 8289 0 1 2 0 [0,1,2,3,5,6,7,8,9])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10789 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10181 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10163 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2344 1 2 0 0 [3,5,6,7,1])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2510 1 2 0 0 [3,5,7,2,1])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,8])) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5))
]
private theorem sl177_ok : checkNarSlice certNarTbl 10945 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 10178 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,4])))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1])))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 2 0 1 0 [6,0,1,2,5]))) (BP 2 (DR 6) (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])))) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 2491 1 0 2 0 [3,4,1,6,8]))))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2])))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 2) (DF 3) (DF 2)) (SB (SW 1792 1 0 0 0 [7,3,5,4,6,0,1])) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 6) (DF 5))
]
private theorem sl178_ok : checkNarSlice certNarTbl 10947 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10178 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 2 0 1 0 [6,0,1,2,5])) (DG 5 1)) (BP 2 (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 2491 1 0 2 0 [3,4,1,6,8])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3])) (DN (SW 2491 2 0 1 0 [6,7,1,3,5]))) (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0))))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 6) (DF 5))
]
private theorem sl179_ok : checkNarSlice certNarTbl 10948 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2348 0 2 1 0 [0,6,9,8,4]))) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))) (DG 5 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9]))) (DG 5 0)) (BS 2 (BP 2 (DR 6) (DN (SW 2491 1 0 2 0 [3,4,1,6,8]))) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))) (DG 5 0)))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 105 2 0 0 0 [4,5,8])) (DF 2) (DF 3) (DF 2)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6))
]
private theorem sl180_ok : checkNarSlice certNarTbl 10949 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2348 0 2 1 0 [0,6,9,8,4])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2864 1 0 2 0 [3,4,5,2,1,9])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 2491 1 0 2 0 [3,4,1,6,8])) (DG 5 1)) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)) (DG 5 0)))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 159 2 0 0 0 [4,5,8])) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9))
]
private theorem sl181_ok : checkNarSlice certNarTbl 10950 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10183 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2475 2 1 0 0 [6,8,7,4,3])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2475 2 0 1 0 [6,7,8,1,2])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 9 0) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2473 2 0 1 0 [6,7,8,1,4])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 53 2 0 0 0 [4,8])) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 7 0)) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DG 7 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3074 2 0 1 0 [6,7,8,0,1,4]))) (BP 2 (DG 5 1) (DN (SW 10783 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 4 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2))
]
private theorem sl182_ok : checkNarSlice certNarTbl 10951 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DG 6 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 10786 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (DG 1 0)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 744 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (BP 1 (DG 2 1) (BS 2 (DG 6 0) (BP 2 (DN (SW 10787 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1))))) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 203 2 0 0 0 [5,5,4,7])) (DG 3 1))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10167 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10278 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,5])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2506 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl183_ok : checkNarSlice certNarTbl 10953 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10168 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 2 0 0 [0,1,3,7])) (DG 3 1)) (BP 2 (DG 9 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 10956 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10169 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 745 2 1 0 0 [6,9,8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10159 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5464 0 1 2 0 [0,1,2,3,4,6,7,9])) (DG 7 0))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,4])) (DG 5 1)) (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,4])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3092 2 0 1 0 [6,7,0,1,2,3])) (DN (SW 2490 2 0 1 0 [6,7,1,2,3]))) (BP 2 (DN (SW 10775 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0))) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 203 1 0 0 0 [1,1,0,2])) (DG 5 0))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 6) (DF 5))
]
private theorem sl185_ok : checkNarSlice certNarTbl 10957 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10174 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10160 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,4])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2180 2 0 1 0 [6,7,1,3])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10176 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,3])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl186_ok : checkNarSlice certNarTbl 10958 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10177 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 745 0 1 0 0 [0,1,2,3])) (DG 5 1)) (BP 2 (DG 9 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1082 2 0 0 0 [5,4,7,6,2])) (DR 4)) (BP 2 (DG 7 0) (DR 4))) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 7 1) (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3])) (DN (SW 2491 2 0 1 0 [6,7,1,3,5]))) (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 6) (DF 6) (DF 6) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 6) (DF 6))
]
private theorem sl187_ok : checkNarSlice certNarTbl 10960 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (SB (SW 1312 1 0 0 0 [7,3,5,6,0,1])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)) (DG 5 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9))
]
private theorem sl188_ok : checkNarSlice certNarTbl 10962 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))) (DG 5 0))) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0))) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3])) (DN (SW 2491 2 0 1 0 [6,7,1,3,5]))) (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0))) (BS 2 (DG 5 0) (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)))) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1822 2 0 0 0 [4,5,8,6,3,0,1]))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 201 0 0 0 0 [6,6,0,1])) (DF 5) (DF 6) (DF 5))
]
private theorem sl189_ok : checkNarSlice certNarTbl 10964 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10162 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1])))) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3088 2 0 1 0 [6,7,8,0,1,3]))) (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2])))) (DG 1 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2])))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (SB (SW 1796 0 1 0 0 [6,0,1,2,7,3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5))
]
private theorem sl190_ok : checkNarSlice certNarTbl 10966 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 746 2 0 0 0 [6,9,7,1])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 9 0)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4])) (DG 9 0)) (DG 5 0))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2])) (DG 8 0)) (DL 4)) (DG 1 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 9)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 5780 2 1 0 0 [6,9,8,7,3,4,2,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 746 2 0 0 0 [6,9,7,1]))) (DG 5 0)) (DG 2 1)) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 10770 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 10776 2 0 1 0 [6,9,7,8,0,1,2,3,5,4]))) (DG 5 0))) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 1844 2 0 0 0 [5,4,8,7,6,1,2]))) (DL 4)) (DG 1 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6))
]
private theorem sl191_ok : checkNarSlice certNarTbl 10967 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10164 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 4091 0 2 1 0 [0,1,3,7,8,4,5])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2139 2 0 1 0 [7,0,3,2])) (DG 3 1)) (BP 2 (DN (SW 307 2 0 0 0 [7,0,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1356 0 1 0 0 [0,3,2,7,5,6])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 197 2 0 0 0 [5,1,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1432 0 2 0 0 [0,4,2,3,6,7])) (DF 2) (DF 2) (DF 2))
]
private theorem sl192_ok : checkNarSlice certNarTbl 10969 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10166 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 2879 1 0 2 0 [4,5,0,3,7,8])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 975 0 1 0 0 [0,1,2,4,5])) (DG 3 1)) (BP 2 (DN (SW 307 1 2 0 0 [4,7,8])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2877 1 0 2 0 [4,5,0,2,3,9])) (DG 3 1)) (BP 2 (DN (SW 307 2 0 0 0 [7,0,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1)) (BP 2 (DN (SW 307 0 1 0 0 [0,4,5])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [4,7,6])) (DG 2 1)) (DL 7)) (DG 3 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 121 1 0 0 0 [2,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 1162 0 2 0 0 [4,0,1,3,6,8])) (DF 2) (DF 2) (DF 2))
]
private theorem sl193_ok : checkNarSlice certNarTbl 10970 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10165 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)) (BP 2 (DN (SW 3881 0 2 1 0 [0,1,3,2,8,4,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2960 0 1 2 0 [0,2,4,6,7,9])) (DG 3 1)) (BP 2 (DN (SW 2857 0 1 2 0 [0,1,2,3,5,6])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3201 0 1 2 0 [0,1,2,3,5,9])) (DG 3 1)) (BP 2 (DN (SW 3200 0 2 1 0 [0,1,3,2,9,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 307 1 0 0 0 [4,0,2])) (DG 3 1)) (BP 2 (DN (SW 307 1 0 0 0 [4,0,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1913 0 2 0 0 [0,1,2,3,4,5,7,6])) (DG 3 1)) (DL 4)) (DG 2 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 197 1 0 0 0 [2,0,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 1432 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (DF 3) (SB (SW 1162 0 1 0 0 [7,0,1,2,4,5])) (DF 3) (DF 3) (DF 3))
]
private theorem sl194_ok : checkNarSlice certNarTbl 10971 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10192 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10663 2 0 1 0 [7,9,8,0,2,1,3,6,4,5])) (DG 2 1)) (BP 2 (DG 9 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 1 1)))))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,4])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 10538 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (BP 2 (DR 7) (DN (SW 3202 2 1 0 0 [7,9,8,5,0,3]))))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 10520 2 1 0 0 [7,9,8,4,6,5,0,3,2,1]))) (BP 2 (DG 6 1) (DN (SW 4393 1 0 2 0 [4,5,0,1,3,7,9])))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3206 1 0 2 0 [4,5,0,1,3,9]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 199 2 0 0 0 [5,1,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl195_ok : checkNarSlice certNarTbl 10972 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 9 0) (DN (SW 10540 1 2 0 0 [4,5,6,8,9,7,0,2,3,1]))) (BP 2 (DG 9 0) (DN (SW 4203 1 2 0 0 [4,6,9,7,0,2,3]))))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3202 1 2 0 0 [4,5,6,7,0,2]))) (BP 2 (DG 6 1) (DN (SW 5967 1 2 0 0 [4,5,6,9,7,0,2,1])))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,9]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 9) (DF 3) (DF 9) (DF 3)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10538 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (BP 2 (DN (SW 3202 2 1 0 0 [7,9,8,5,0,3])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10520 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (BP 2 (DN (SW 4393 1 0 2 0 [4,5,0,1,3,7,9])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,9])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl196_ok : checkNarSlice certNarTbl 10974 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10538 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (BP 2 (DN (SW 10520 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3202 1 2 0 0 [4,5,6,8,0,2])) (DG 3 1)) (BP 2 (DN (SW 4393 2 0 1 0 [7,8,0,1,2,4,5])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 3206 2 0 1 0 [7,8,0,1,2,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10540 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1)) (BP 2 (DN (SW 4203 1 2 0 0 [4,6,9,7,0,2,3])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3202 1 2 0 0 [4,5,6,7,0,2])) (DG 3 1)) (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,9,7,0,2,1])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,9])) (DG 3 1)))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl197_ok : checkNarSlice certNarTbl 10976 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 10540 2 1 0 0 [7,9,8,6,5,4,0,3,2,1])) (DG 3 1)) (BP 2 (DN (SW 3202 2 1 0 0 [7,9,8,4,0,3])) (DG 3 1)))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 4203 2 1 0 0 [7,8,5,4,0,3,2])) (DG 3 1)) (BP 2 (DN (SW 5967 2 1 0 0 [7,9,8,5,4,0,3,1])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,9])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10564 1 0 2 0 [4,5,6,0,2,1,3,7,8,9]))))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 10318 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10969 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))))) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 4150 2 1 0 0 [7,8,6,5,0,3,2])))))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl198_ok : checkNarSlice certNarTbl 10978 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10564 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])) (DG 3 1)))) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 10318 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 10969 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 3 1)))) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 4150 2 1 0 0 [7,8,6,5,0,3,2])) (DG 3 1))))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 10520 1 2 0 0 [4,5,6,7,9,8,0,2,3,1]))) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4393 2 0 1 0 [7,8,0,1,2,4,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3206 2 0 1 0 [7,8,0,1,2,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl199_ok : checkNarSlice certNarTbl 10981 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 7) (DN (SW 3202 2 1 0 0 [7,9,8,4,0,3]))) (DG 3 0))) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 2 1 0 0 [7,9,8,5,4,0,3,1]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 3286 0 1 2 0 [0,1,2,3,5,9]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 105 2 0 0 0 [1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 10520 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])) (DG 3 1)) (DG 3 0))) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 4393 2 0 1 0 [7,8,0,1,2,4,5])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3206 2 0 1 0 [7,8,0,1,2,5])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl200_ok : checkNarSlice certNarTbl 10984 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 10534 2 1 0 0 [6,9,8,7,3,5,4,0,2,1]))) (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,9,7]))))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9]))) (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])))))) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2])))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (SB (SW 1196 1 0 0 0 [7,3,5,4,6,0])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10534 2 1 0 0 [6,9,8,7,3,5,4,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 3091 1 2 0 0 [3,5,4,6,9,7])) (DG 5 1)))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 10317 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])) (DG 7 0)) (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,9])) (DG 7 0))))) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 1) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 7) (DF 5) (DF 6) (DF 6))
]
private theorem sl201_ok : checkNarSlice certNarTbl 10986 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10564 1 2 0 0 [3,5,4,6,8,9,7,0,2,1]))))) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 10318 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))))) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (DG 7 1))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 7) (DF 6) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 10537 2 1 0 0 [6,9,8,7,5,4,3,0,2,1]))) (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2]))))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2]))) (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])))))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DG 5 0)) (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2])))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1657 1 0 0 0 [7,5,4,3,6,0,2])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl202_ok : checkNarSlice certNarTbl 10988 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 10537 2 1 0 0 [6,9,8,7,5,4,3,0,2,1])) (DG 5 1)) (BP 2 (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])) (DG 5 1)))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3332 1 2 0 0 [4,5,3,8,7,2])) (DG 7 0)) (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0))))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 7 1) (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 5) (DF 7) (DF 5) (DF 6) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 10969 2 1 0 0 [6,9,8,7,5,4,3,0,2,1]))))) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4150 0 1 2 0 [0,2,3,4,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (DG 7 1))))))) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 5) (DF 5) (DF 6) (DF 7) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl203_ok : checkNarSlice certNarTbl 10990 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2]))) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1]))) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 1121 2 0 0 0 [6,9,7,0,1]))) (DG 5 0))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 49 1 0 0 0 [0,2]))) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 5798 2 1 0 0 [6,9,8,7,5,4,3,2])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 8674 2 1 0 0 [6,9,8,7,4,3,0,2,1])) (DG 7 0)) (DG 5 0)))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 1121 2 0 0 0 [6,9,7,0,1])) (DG 7 0)) (DG 5 0))))))) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,2])) (DG 5 0)) (DG 3 0)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl204_ok : checkNarSlice certNarTbl 10992 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10538 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (BP 2 (DN (SW 3202 2 1 0 0 [7,9,8,5,0,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 10520 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])) (DG 3 1)) (BP 2 (DN (SW 4393 1 0 2 0 [4,5,0,1,3,7,9])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3206 1 0 2 0 [4,5,0,1,3,9])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 201 2 0 0 0 [1,1,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 10540 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])) (DG 3 1)) (BP 2 (DN (SW 4203 1 2 0 0 [4,6,9,7,0,2,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3202 1 2 0 0 [4,5,6,7,0,2])) (DG 3 1)) (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,9,7,0,2,1])) (DG 3 1))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3286 0 1 2 0 [0,1,2,3,5,9])) (DG 3 1))) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 0) (SB (SW 201 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl205_ok : checkNarSlice certNarTbl 10994 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10564 1 0 2 0 [4,5,6,0,2,1,3,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 10318 2 1 0 0 [7,9,8,4,6,5,0,3,2,1])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10543 1 2 0 0 [4,5,6,7,9,8,0,2,3,1])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 4496 0 1 2 0 [0,1,2,3,5,6,8])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 9 0) (DN (SW 10544 1 2 0 0 [4,5,6,8,9,7,0,2,3,1])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 4496 0 1 2 0 [0,1,2,3,5,6,7])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 9) (DF 3) (DF 3) (DF 3) (DF 3) (DF 9) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 10969 0 1 2 0 [0,1,2,3,4,5,6,7,8,9])))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 6 1) (DN (SW 4150 2 1 0 0 [7,8,6,5,0,3,2])))) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl206_ok : checkNarSlice certNarTbl 10996 sl206 = true := rfl

theorem nar_part21_ok : ∀ i, 10500 ≤ i → i < 11000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 10796
  · 
    by_cases h1 : i < 10663
    · 
      by_cases h2 : i < 10563
      · 
        by_cases h3 : i < 10529
        · 
          by_cases h4 : i < 10512
          · 
            by_cases h5 : i < 10506
            · 
              by_cases h6 : i < 10502
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 10502; omega)
              · 
                by_cases h7 : i < 10504
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 10504; omega)
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 10506; omega)
            · 
              by_cases h8 : i < 10508
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 10508; omega)
              · 
                by_cases h9 : i < 10510
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 10510; omega)
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 10512; omega)
          · 
            by_cases h10 : i < 10521
            · 
              by_cases h11 : i < 10515
              · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 10515; omega)
              · 
                by_cases h12 : i < 10518
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 10518; omega)
                · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 10521; omega)
            · 
              by_cases h13 : i < 10523
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 10523; omega)
              · 
                by_cases h14 : i < 10525
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 10525; omega)
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 10529; omega)
        · 
          by_cases h15 : i < 10545
          · 
            by_cases h16 : i < 10538
            · 
              by_cases h17 : i < 10531
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 10531; omega)
              · 
                by_cases h18 : i < 10535
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 10535; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 10538; omega)
            · 
              by_cases h19 : i < 10541
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 10541; omega)
              · 
                by_cases h20 : i < 10543
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 10543; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 10545; omega)
          · 
            by_cases h21 : i < 10553
            · 
              by_cases h22 : i < 10548
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 10548; omega)
              · 
                by_cases h23 : i < 10551
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 10551; omega)
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 10553; omega)
            · 
              by_cases h24 : i < 10558
              · 
                by_cases h25 : i < 10555
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 10555; omega)
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 10558; omega)
              · 
                by_cases h26 : i < 10560
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 10560; omega)
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 10563; omega)
      · 
        by_cases h27 : i < 10613
        · 
          by_cases h28 : i < 10586
          · 
            by_cases h29 : i < 10572
            · 
              by_cases h30 : i < 10565
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 10565; omega)
              · 
                by_cases h31 : i < 10568
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 10568; omega)
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 10572; omega)
            · 
              by_cases h32 : i < 10577
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 10577; omega)
              · 
                by_cases h33 : i < 10582
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 10582; omega)
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 10586; omega)
          · 
            by_cases h34 : i < 10596
            · 
              by_cases h35 : i < 10589
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 10589; omega)
              · 
                by_cases h36 : i < 10592
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 10592; omega)
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 10596; omega)
            · 
              by_cases h37 : i < 10605
              · 
                by_cases h38 : i < 10601
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 10601; omega)
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 10605; omega)
              · 
                by_cases h39 : i < 10609
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 10609; omega)
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 10613; omega)
        · 
          by_cases h40 : i < 10632
          · 
            by_cases h41 : i < 10622
            · 
              by_cases h42 : i < 10616
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 10616; omega)
              · 
                by_cases h43 : i < 10619
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 10619; omega)
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 10622; omega)
            · 
              by_cases h44 : i < 10625
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 10625; omega)
              · 
                by_cases h45 : i < 10628
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 10628; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 10632; omega)
          · 
            by_cases h46 : i < 10647
            · 
              by_cases h47 : i < 10637
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 10637; omega)
              · 
                by_cases h48 : i < 10643
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 10643; omega)
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 10647; omega)
            · 
              by_cases h49 : i < 10655
              · 
                by_cases h50 : i < 10651
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 10651; omega)
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 10655; omega)
              · 
                by_cases h51 : i < 10659
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 10659; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 10663; omega)
    · 
      by_cases h52 : i < 10742
      · 
        by_cases h53 : i < 10702
        · 
          by_cases h54 : i < 10681
          · 
            by_cases h55 : i < 10671
            · 
              by_cases h56 : i < 10666
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 10666; omega)
              · 
                by_cases h57 : i < 10668
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 10668; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 10671; omega)
            · 
              by_cases h58 : i < 10677
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 10677; omega)
              · 
                by_cases h59 : i < 10679
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 10679; omega)
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 10681; omega)
          · 
            by_cases h60 : i < 10690
            · 
              by_cases h61 : i < 10685
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 10685; omega)
              · 
                by_cases h62 : i < 10687
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 10687; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 10690; omega)
            · 
              by_cases h63 : i < 10698
              · 
                by_cases h64 : i < 10694
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 10694; omega)
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 10698; omega)
              · 
                by_cases h65 : i < 10700
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 10700; omega)
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 10702; omega)
        · 
          by_cases h66 : i < 10718
          · 
            by_cases h67 : i < 10709
            · 
              by_cases h68 : i < 10705
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 10705; omega)
              · 
                by_cases h69 : i < 10707
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 10707; omega)
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 10709; omega)
            · 
              by_cases h70 : i < 10711
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 10711; omega)
              · 
                by_cases h71 : i < 10715
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 10715; omega)
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 10718; omega)
          · 
            by_cases h72 : i < 10727
            · 
              by_cases h73 : i < 10721
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 10721; omega)
              · 
                by_cases h74 : i < 10724
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 10724; omega)
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 10727; omega)
            · 
              by_cases h75 : i < 10736
              · 
                by_cases h76 : i < 10731
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 10731; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 10736; omega)
              · 
                by_cases h77 : i < 10739
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 10739; omega)
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 10742; omega)
      · 
        by_cases h78 : i < 10772
        · 
          by_cases h79 : i < 10755
          · 
            by_cases h80 : i < 10749
            · 
              by_cases h81 : i < 10745
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 10745; omega)
              · 
                by_cases h82 : i < 10748
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 10748; omega)
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 10749; omega)
            · 
              by_cases h83 : i < 10750
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 10750; omega)
              · 
                by_cases h84 : i < 10752
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 10752; omega)
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 10755; omega)
          · 
            by_cases h85 : i < 10763
            · 
              by_cases h86 : i < 10758
              · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 10758; omega)
              · 
                by_cases h87 : i < 10761
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 10761; omega)
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 10763; omega)
            · 
              by_cases h88 : i < 10769
              · 
                by_cases h89 : i < 10766
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 10766; omega)
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 10769; omega)
              · 
                by_cases h90 : i < 10771
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 10771; omega)
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 10772; omega)
        · 
          by_cases h91 : i < 10781
          · 
            by_cases h92 : i < 10776
            · 
              by_cases h93 : i < 10773
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 10773; omega)
              · 
                by_cases h94 : i < 10774
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 10774; omega)
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 10776; omega)
            · 
              by_cases h95 : i < 10778
              · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 10778; omega)
              · 
                by_cases h96 : i < 10780
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 10780; omega)
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 10781; omega)
          · 
            by_cases h97 : i < 10786
            · 
              by_cases h98 : i < 10782
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 10782; omega)
              · 
                by_cases h99 : i < 10784
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 10784; omega)
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 10786; omega)
            · 
              by_cases h100 : i < 10791
              · 
                by_cases h101 : i < 10788
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 10788; omega)
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 10791; omega)
              · 
                by_cases h102 : i < 10793
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 10793; omega)
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 10796; omega)
  · 
    by_cases h103 : i < 10909
    · 
      by_cases h104 : i < 10863
      · 
        by_cases h105 : i < 10831
        · 
          by_cases h106 : i < 10806
          · 
            by_cases h107 : i < 10802
            · 
              by_cases h108 : i < 10799
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 10799; omega)
              · 
                by_cases h109 : i < 10801
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 10801; omega)
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 10802; omega)
            · 
              by_cases h110 : i < 10803
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 10803; omega)
              · 
                by_cases h111 : i < 10805
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 10805; omega)
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 10806; omega)
          · 
            by_cases h112 : i < 10816
            · 
              by_cases h113 : i < 10809
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 10809; omega)
              · 
                by_cases h114 : i < 10812
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 10812; omega)
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 10816; omega)
            · 
              by_cases h115 : i < 10825
              · 
                by_cases h116 : i < 10821
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 10821; omega)
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 10825; omega)
              · 
                by_cases h117 : i < 10829
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 10829; omega)
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 10831; omega)
        · 
          by_cases h118 : i < 10846
          · 
            by_cases h119 : i < 10841
            · 
              by_cases h120 : i < 10834
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 10834; omega)
              · 
                by_cases h121 : i < 10838
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 10838; omega)
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 10841; omega)
            · 
              by_cases h122 : i < 10844
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 10844; omega)
              · 
                by_cases h123 : i < 10845
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 10845; omega)
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 10846; omega)
          · 
            by_cases h124 : i < 10853
            · 
              by_cases h125 : i < 10848
              · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 10848; omega)
              · 
                by_cases h126 : i < 10850
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 10850; omega)
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 10853; omega)
            · 
              by_cases h127 : i < 10857
              · 
                by_cases h128 : i < 10855
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 10855; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 10857; omega)
              · 
                by_cases h129 : i < 10860
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 10860; omega)
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 10863; omega)
      · 
        by_cases h130 : i < 10886
        · 
          by_cases h131 : i < 10871
          · 
            by_cases h132 : i < 10866
            · 
              by_cases h133 : i < 10864
              · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 10864; omega)
              · 
                by_cases h134 : i < 10865
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 10865; omega)
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 10866; omega)
            · 
              by_cases h135 : i < 10868
              · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 10868; omega)
              · 
                by_cases h136 : i < 10870
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 10870; omega)
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 10871; omega)
          · 
            by_cases h137 : i < 10875
            · 
              by_cases h138 : i < 10872
              · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 10872; omega)
              · 
                by_cases h139 : i < 10873
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 10873; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 10875; omega)
            · 
              by_cases h140 : i < 10881
              · 
                by_cases h141 : i < 10878
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 10878; omega)
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 10881; omega)
              · 
                by_cases h142 : i < 10884
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 10884; omega)
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 10886; omega)
        · 
          by_cases h143 : i < 10896
          · 
            by_cases h144 : i < 10891
            · 
              by_cases h145 : i < 10888
              · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 10888; omega)
              · 
                by_cases h146 : i < 10889
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 10889; omega)
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 10891; omega)
            · 
              by_cases h147 : i < 10892
              · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 10892; omega)
              · 
                by_cases h148 : i < 10894
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 10894; omega)
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 10896; omega)
          · 
            by_cases h149 : i < 10904
            · 
              by_cases h150 : i < 10899
              · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 10899; omega)
              · 
                by_cases h151 : i < 10902
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 10902; omega)
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 10904; omega)
            · 
              by_cases h152 : i < 10907
              · 
                by_cases h153 : i < 10906
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 10906; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 10907; omega)
              · 
                by_cases h154 : i < 10908
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 10908; omega)
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 10909; omega)
    · 
      by_cases h155 : i < 10950
      · 
        by_cases h156 : i < 10928
        · 
          by_cases h157 : i < 10917
          · 
            by_cases h158 : i < 10913
            · 
              by_cases h159 : i < 10911
              · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 10911; omega)
              · 
                by_cases h160 : i < 10912
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 10912; omega)
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 10913; omega)
            · 
              by_cases h161 : i < 10914
              · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 10914; omega)
              · 
                by_cases h162 : i < 10915
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 10915; omega)
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 10917; omega)
          · 
            by_cases h163 : i < 10920
            · 
              by_cases h164 : i < 10918
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 10918; omega)
              · 
                by_cases h165 : i < 10919
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 10919; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 10920; omega)
            · 
              by_cases h166 : i < 10925
              · 
                by_cases h167 : i < 10921
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 10921; omega)
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 10925; omega)
              · 
                by_cases h168 : i < 10926
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 10926; omega)
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 10928; omega)
        · 
          by_cases h169 : i < 10939
          · 
            by_cases h170 : i < 10936
            · 
              by_cases h171 : i < 10931
              · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 10931; omega)
              · 
                by_cases h172 : i < 10934
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 10934; omega)
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 10936; omega)
            · 
              by_cases h173 : i < 10937
              · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 10937; omega)
              · 
                by_cases h174 : i < 10938
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 10938; omega)
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 10939; omega)
          · 
            by_cases h175 : i < 10945
            · 
              by_cases h176 : i < 10941
              · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 10941; omega)
              · 
                by_cases h177 : i < 10943
                · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 10943; omega)
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 10945; omega)
            · 
              by_cases h178 : i < 10948
              · 
                by_cases h179 : i < 10947
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 10947; omega)
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 10948; omega)
              · 
                by_cases h180 : i < 10949
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 10949; omega)
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 10950; omega)
      · 
        by_cases h181 : i < 10971
        · 
          by_cases h182 : i < 10960
          · 
            by_cases h183 : i < 10956
            · 
              by_cases h184 : i < 10951
              · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 10951; omega)
              · 
                by_cases h185 : i < 10953
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 10953; omega)
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 10956; omega)
            · 
              by_cases h186 : i < 10957
              · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 10957; omega)
              · 
                by_cases h187 : i < 10958
                · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 10958; omega)
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 10960; omega)
          · 
            by_cases h188 : i < 10966
            · 
              by_cases h189 : i < 10962
              · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 10962; omega)
              · 
                by_cases h190 : i < 10964
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 10964; omega)
                · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 10966; omega)
            · 
              by_cases h191 : i < 10969
              · 
                by_cases h192 : i < 10967
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 10967; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 10969; omega)
              · 
                by_cases h193 : i < 10970
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 10970; omega)
                · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 10971; omega)
        · 
          by_cases h194 : i < 10984
          · 
            by_cases h195 : i < 10976
            · 
              by_cases h196 : i < 10972
              · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 10972; omega)
              · 
                by_cases h197 : i < 10974
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 10974; omega)
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 10976; omega)
            · 
              by_cases h198 : i < 10978
              · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 10978; omega)
              · 
                by_cases h199 : i < 10981
                · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 10981; omega)
                · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 10984; omega)
          · 
            by_cases h200 : i < 10990
            · 
              by_cases h201 : i < 10986
              · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 10986; omega)
              · 
                by_cases h202 : i < 10988
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 10988; omega)
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 10990; omega)
            · 
              by_cases h203 : i < 10994
              · 
                by_cases h204 : i < 10992
                · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 10992; omega)
                · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 10994; omega)
              · 
                by_cases h205 : i < 10996
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 10996; omega)
                · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 11000; omega)

end NarP21

end XYXAvoid
