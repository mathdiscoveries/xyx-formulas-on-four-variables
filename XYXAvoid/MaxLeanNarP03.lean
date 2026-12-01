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
# Shared Narayana Library Verification Part 3 (states 1500..1999)
-/

@[expose] public section

namespace XYXAvoid

section NarP03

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
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 3 1))) (DG 1 0)))) (DF 3) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 3 1)) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 3 1))) (DG 1 0)))) (DF 3) (SB (SW 172 0 0 0 0 [0,4,1])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1536 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 172 0 0 0 0 [0,3,1])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 1103 0 1 0 0 [1,2,3,4,5])) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DR 3) (DN (SW 1068 1 0 0 0 [4,3,5,1,2])))) (DG 1 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 57 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1497 0 1 0 0 [0,2,1,3,4,5])) (DN (SW 1500 0 1 0 0 [0,2,1,3,4,5])))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 207 0 0 0 0 [0,4,1,3])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 1500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 1499 0 1 0 0 [0,2,1,3,5,4])) (DG 4 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 149 0 0 0 0 [0,0,2])) (DN (SW 149 0 0 0 0 [0,0,2]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 206 0 0 0 0 [0,4,3,2])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 149 0 0 0 0 [0,0,2])) (DG 3 1)))))) (DF 3) (SB (SW 206 0 0 0 0 [0,4,3,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 173 0 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (DG 2 0)) (BS 1 (DL 4) (BP 1 (DN (SW 1090 0 1 0 0 [0,1,2,4,5])) (DR 4)))))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 4) (DF 2) (SB (SW 199 0 0 0 0 [3,0,0,2])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 1502 0 1 0 0 [0,1,2,3,4,5])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1493 0 1 0 0 [0,1,2,3,4,5]))))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 1507 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1502 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1493 1 0 0 0 [3,5,4,0,2,1])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1493 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1092 0 1 0 0 [0,1,2,3,5]))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 728 1 0 0 0 [3,4,0,1])) (DR 3)) (BP 1 (DG 5 0) (DR 3))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DR 3)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1493 1 0 0 0 [3,5,4,0,2,1])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1092 0 1 0 0 [0,1,2,3,5])) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 172 0 0 0 0 [0,3,1])) (DN (SW 51 0 0 0 0 [0,2])))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1491 1 0 0 0 [3,2,5,4,0,1])) (DR 3))) (BS 1 (DL 3) (BP 1 (DN (SW 1092 1 0 0 0 [3,5,4,0,1])) (DR 3)))))) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 172 0 0 0 0 [0,2,1])) (DN (SW 170 0 0 0 0 [0,2,1])))))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 3) (BP 1 (DG 2 1) (DN (SW 1502 0 1 0 0 [0,1,2,3,4,5]))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1502 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 1513 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 855 1 0 0 0 [3,5,4,1,2])) (DG 4 0))) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0))) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 852 0 1 0 0 [0,2,1,3,5])) (DG 3 1))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 4 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (BP 1 (DR 3) (DG 4 0))) (DG 1 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 4 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1537 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 207 0 0 0 0 [0,3,1,2])) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 207 1 0 0 0 [1,0,3,2])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1538 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1))) (DG 1 0)))) (DF 2) (SB (SW 207 0 0 0 0 [0,3,1,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 1519 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 65 1 0 0 0 [5,4])) (DG 4 0))) (DG 1 0)))) (DF 0) (SB (SW 175 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1103 0 1 0 0 [1,2,3,4,5])) (DG 5 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 4 0))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1114 0 1 0 0 [0,1,2,3,5])) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DG 5 0)) (BP 1 (DG 3 1) (DN (SW 176 0 0 0 0 [0,2,1]))))))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [0,2,1])) (DG 5 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DG 5 0))) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 1527 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 762 0 1 0 0 [0,1,2,5]))) (BP 1 (DG 2 1) (DN (SW 160 1 0 0 0 [3,3,5])))) (DG 1 0)))) (TR (D (BS 0 (DL 3) (BP 0 (DN (SW 49 0 0 0 0 [3,1])) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 401 1 0 0 0 [3,5,4])) (DG 2 1)))) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1117 0 1 0 0 [0,1,3,4,5])) (DG 5 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (SB (SW 175 1 0 0 0 [0,1,3])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 2 1)) (BP 1 (DN (SW 218 1 0 0 0 [5,2])) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [1,4])) (DG 5 0)) (BP 1 (DN (SW 1118 0 1 0 0 [0,1,2,3,5])) (DG 5 0))) (DG 1 0)))) (DF 2) (SB (SW 176 0 0 0 0 [3,2,1])) (DF 2) (DF 2) (SB (SW 175 0 0 0 0 [3,0,1])) (DF 2) (DF 5) (DF 2)) (DF 1) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,1,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 1534 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 2 1)) (BP 1 (DN (SW 218 1 0 0 0 [5,2])) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [1,4])) (DG 5 0)) (BP 1 (DN (SW 1118 0 1 0 0 [0,1,2,3,5])) (DG 5 0))) (DG 1 0)))) (DF 2) (SB (SW 176 0 0 0 0 [3,2,1])) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DN (SW 50 0 0 0 0 [3,1])) (DG 1 0))))) (DF 2) (DF 5) (DF 2)) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (DN (SW 50 1 0 0 0 [0,3])) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 425 0 1 0 0 [0,1,2]))) (BP 1 (DG 2 1) (DN (SW 1117 1 0 0 0 [3,5,0,2,1])))) (DG 1 0)))) (TR (D (BS 0 (DL 3) (BP 0 (DN (SW 50 0 0 0 0 [3,1])) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 1090 0 1 0 0 [1,2,3,4,5])) (DR 4)) (DG 3 0)) (DR 1)))) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [1,1,4,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2])) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [3,5,4])) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [2,5,4])) (DG 3 0)) (DL 2)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))
]
private theorem sl6_ok : checkNarSlice certNarTbl 1537 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1162 0 1 0 0 [0,1,2,3,4,5])) (DG 3 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 287 1 0 0 0 [3,4,1])) (DN (SW 737 0 1 0 0 [0,1,2,4]))) (BP 1 (DN (SW 743 1 0 0 0 [3,5,4,1])) (DG 5 0))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 71 0 0 0 0 [0,3,1])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 764 1 0 0 0 [2,5,3,1])) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1509 1 0 0 0 [2,4,5,3,0,1])) (DG 4 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 206 1 0 0 0 [1,0,2,4])) (DG 3 0))))) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 176 0 0 0 0 [0,2,1])) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [0,2,1])) (DG 5 0)) (DG 3 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 1542 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 640 0 1 0 0 [0,2,3,4])) (DG 3 1)) (BP 1 (DN (SW 1420 0 1 0 0 [0,1,2,3,4,5])) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [2,5])) (DN (SW 764 0 1 0 0 [0,2,3,5]))) (BP 1 (DN (SW 1508 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1509 0 1 0 0 [0,1,2,3,4,5])))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 169 1 0 0 0 [0,1,2])) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 175 0 0 0 0 [4,0,2])) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (BP 1 (DG 3 1) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 401 0 1 0 0 [0,2,3]))) (BP 1 (DG 3 1) (DN (SW 160 1 0 0 0 [4,4,5])))) (DG 1 0)))) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 2 0)) (BP 0 (DN (SW 66 0 0 0 0 [2,3])) (DG 1 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 638 0 1 0 0 [0,2,3,4])) (DG 3 1)) (BP 1 (DN (SW 1789 0 1 0 0 [0,1,2,3,4,4,5])) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 651 1 0 0 0 [4,5,3,2])) (DG 3 1)) (BP 1 (DN (SW 1101 0 1 0 0 [0,1,2,3,4])) (DG 3 1))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 203 1 0 0 0 [1,1,0,2])) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 639 0 1 0 0 [0,2,3,5])) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 745 0 1 0 0 [0,1,3,4])) (DG 3 1)) (BP 1 (DG 5 0) (DG 3 1))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 1547 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1355 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (BP 1 (DN (SW 1421 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 746 1 0 0 0 [3,5,4,1])) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DN (SW 1421 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 746 0 1 0 0 [0,1,2,5]))) (BP 1 (DN (SW 1513 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [0,0,1,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 744 0 1 0 0 [0,1,2,5]))) (BP 1 (DG 2 1) (DN (SW 1515 0 1 0 0 [0,1,2,3,4,5])))) (DG 1 0)))) (SB (SW 201 0 0 0 0 [3,3,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1354 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DN (SW 745 0 1 0 0 [0,1,2,4])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 1551 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1353 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (BP 1 (DN (SW 975 0 1 0 0 [0,1,2,3,4])) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (BS 1 (BP 1 (DN (SW 975 1 0 0 0 [3,5,4,0,2])) (DG 2 1)) (BP 1 (DN (SW 307 0 1 0 0 [0,3,4])) (DG 2 1))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 121 0 0 0 0 [0,3,2])) (DG 2 0)) (DL 3)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 121 1 0 0 0 [1,0,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1105 0 1 0 0 [0,1,3,4,5]))) (BP 1 (DG 1 1) (DN (SW 160 1 0 0 0 [2,2,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 160 1 0 0 0 [2,2,5]))))))) (TR (D (BS 0 (DL 2) (BP 0 (DN (SW 169 0 0 0 0 [2,0,1])) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1527 0 1 0 0 [0,1,2,3,5,4])) (DG 4 0)) (DG 2 0)) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 175 1 0 0 0 [0,1,2])) (DG 2 0)) (DL 0)))) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DR 3) (DN (SW 1554 0 1 0 0 [0,1,2,3,4,5])))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 1554 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 1554 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 1543 1 0 0 0 [3,5,4,0,2,1]))) (DG 2 0)) (BS 1 (BP 1 (DR 3) (DN (SW 1121 1 0 0 0 [3,5,4,0,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1543 1 0 0 0 [3,5,4,0,2,1])) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1121 1 0 0 0 [3,5,4,0,1])) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (DN (SW 1554 0 1 0 0 [0,1,2,3,4,5]))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1543 1 0 0 0 [3,5,4,0,2,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1543 1 0 0 0 [3,5,4,0,2,1])) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1126 1 0 0 0 [4,5,3,1,2])) (DG 3 1)))) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 160 0 0 0 0 [0,0,2])) (DG 3 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 203 1 0 0 0 [1,1,0,2])) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl11_ok : checkNarSlice certNarTbl 1559 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1474 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1537 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 176 0 0 0 0 [3,2,1])) (DG 1 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [0,2,3])) (DG 2 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1502 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1493 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DN (SW 172 1 0 0 0 [1,0,3]))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1502 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 176 0 0 0 0 [0,2,1]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1513 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1513 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 1565 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 58 0 0 0 0 [1,2])) (DN (SW 58 0 0 0 0 [1,2]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 58 1 0 0 0 [4,5])) (DN (SW 52 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [0,2,1])) (DG 5 0)) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1513 0 1 0 0 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1888 0 1 0 0 [0,0,1,2,3,3,4,5]))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 177 0 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl13_ok : checkNarSlice certNarTbl 1572 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,3,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1])) (DN (SW 1530 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 207 0 0 0 0 [0,3,1,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 207 1 0 0 0 [1,0,3,2])) (DN (SW 53 1 0 0 0 [1,2]))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1428 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1526 1 0 0 0 [3,5,4,0,2,1]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DN (SW 201 1 0 0 0 [1,1,0,2]))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1597 0 1 0 0 [0,0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1598 0 1 0 0 [0,0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1567 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1275 0 1 0 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 1577 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1718 0 1 0 0 [0,0,1,2,3,4,5]))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1719 0 1 0 0 [0,0,1,2,3,4,5])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1577 0 1 0 0 [0,1,2,3,4,5]))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1627 0 1 0 0 [1,0,3,2,4,6,5])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 6) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DN (SW 186 0 0 0 0 [1,0,4,2])) (DG 2 0)) (DL 1)))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 1) (DN (SW 145 0 0 0 0 [0,3,2]))) (DG 4 0)) (DG 2 0)) (DL 1))) (SB (SW 98 0 0 0 0 [5,1,3])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DG 6 0) (DN (SW 1340 0 1 0 0 [1,0,2,3,5,6]))))) (DL 1))) (DF 4) (DF 6) (DF 3) (DF 3) (DF 4) (DF 4) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 956 0 1 0 0 [1,0,2,3,5])) (DG 3 1)))) (DL 1))) (DF 3) (TR (D (BS 0 (BP 0 (DG 2 0) (DN (SW 193 0 0 0 0 [4,0,2,3]))) (DL 1)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 1583 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 573 1 0 0 0 [4,6,5,1]))) (DL 4)) (BS 1 (DG 5 1) (DL 4))) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 181 0 0 0 0 [0,3,1,2])) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 1)) (BP 0 (BS 1 (BP 1 (DN (SW 1413 0 1 0 0 [1,2,3,4,5,6])) (DR 4)) (DG 3 0)) (DR 1)))) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,1,4,2,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 159 1 0 0 0 [1,0,2])) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 139 1 0 0 0 [2,6,5])) (DG 5 0)) (BP 1 (DN (SW 1229 1 0 0 0 [2,3,6,4,0,1])) (DG 6 0))) (DR 1)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 5 0)) (BP 1 (DG 4 0) (DG 6 0))) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0)) (DF 3) (SB (SW 12 0 0 0 0 [2,1])) (DF 2) (DF 2) (DF 5) (DF 3) (DF 6) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1209 0 1 0 0 [0,3,2,4,5,6])) (DR 6)) (DG 4 0)) (DG 2 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1421 0 1 0 0 [0,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 746 1 0 0 0 [4,6,5,2])) (DG 3 1)) (DG 3 0))) (BP 0 (BS 1 (BP 1 (DN (SW 1513 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 1590 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1353 0 1 0 0 [1,2,3,4,5,6])) (DG 3 1)) (BP 1 (DN (SW 975 0 1 0 0 [1,2,3,4,5])) (DG 3 1))) (BS 1 (DG 3 0) (DG 3 0))) (BP 0 (BS 1 (BP 1 (DN (SW 975 1 0 0 0 [4,6,5,1,3])) (DG 3 1)) (BP 1 (DN (SW 307 0 1 0 0 [1,4,5])) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 126 0 0 0 0 [1,4,3])) (DG 3 0)) (BP 0 (DG 3 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 126 1 0 0 0 [1,0,2])) (DR 0)) (BP 1 (DG 2 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1758 0 1 0 0 [0,1,2,3,4,5,6])) (DG 3 1))) (BS 1 (DG 3 0) (DG 3 0))) (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1543 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1121 0 1 0 0 [1,2,3,4,6])))) (DG 2 0)))) (DF 3) (SB (SW 201 0 0 0 0 [4,4,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 1428 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1526 0 1 0 0 [1,2,3,4,5,6])))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1526 1 0 0 0 [4,6,5,1,3,2])) (DN (SW 1530 0 1 0 0 [1,2,3,4,5,6]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 1595 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1428 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1526 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1526 1 0 0 0 [4,6,5,1,3,2])) (DN (SW 1530 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 4) (BP 0 (DN (SW 201 0 0 0 0 [1,1,4,3])) (DN (SW 53 0 0 0 0 [1,3]))))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 65 1 0 0 0 [6,5])) (DG 5 0))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1139 0 1 0 0 [1,0,2,3,4,6]))) (DG 3 0))) (DL 1))) (SB (SW 91 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1360 1 0 0 0 [4,6,5,0,1,2])) (DG 3 1)) (DG 3 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 0 0 0 0 [0,4])) (DF 3) (DF 3) (DF 3)) (SB (SW 3 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DG 4 0) (BP 1 (DR 5) (DN (SW 1154 0 1 0 0 [0,1,2,3,4,6]))))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 5) (DN (SW 1152 0 1 0 0 [0,1,2,3,4,5]))) (DG 4 0))))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 1598 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 5) (DN (SW 1152 0 1 0 0 [0,1,2,3,4,5]))) (DG 4 0))))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (DN (SW 1876 0 1 0 0 [0,1,2,3,4,4,5,6]))) (DG 3 0))))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 126 1 0 0 0 [0,1,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1665 0 1 0 0 [1,0,2,3,5,4,6])) (DR 4)) (DG 3 0)) (DR 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 81 0 0 0 0 [0,1,3])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1590 1 0 0 0 [4,5,6,1,0,3,2]))) (DG 3 0)) (DR 0)) (DL 1))) (SB (SW 81 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1666 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0)) (DG 3 0)) (DR 0)) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 88 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1667 0 1 0 0 [1,0,2,3,5,4,6])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 93 0 0 0 0 [1,0,3])) (DR 0)) (DL 1)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 183 1 0 0 0 [1,0,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 1604 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1668 0 1 0 0 [1,0,2,4,3,5,6])) (DG 6 0)) (DL 4)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 186 1 0 0 0 [1,0,2,3])) (DG 3 0)) (DL 1)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DN (SW 795 1 0 0 0 [3,4,6,5,0]))) (DL 3)) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 80 0 0 0 0 [0,3,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 39 0 0 0 0 [0,2])) (DG 5 0))) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1722 0 1 0 0 [1,0,2,3,5,4,6])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 919 1 0 0 0 [4,6,5,0,2]))) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 109 1 0 0 0 [1,0,0])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1360 0 1 0 0 [0,1,2,3,4,6]))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 84 0 0 0 0 [0,3,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1623 0 1 0 0 [1,0,3,2,4,6,5])) (DN (SW 1182 0 1 0 0 [1,0,3,2,4,5]))) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 1610 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1624 0 1 0 0 [1,0,3,2,4,5,6])) (DN (SW 1182 0 1 0 0 [1,0,3,2,4,5]))) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1625 0 1 0 0 [1,0,3,2,4,6,5])) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1182 0 1 0 0 [1,0,3,2,4,6])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 6) (DF 5) (DF 6) (DF 4) (DF 6) (DF 4) (DF 5) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1182 0 1 0 0 [1,0,3,2,4,5])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 5) (DF 5) (DF 4) (DF 5) (DF 4) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 1) (DN (SW 1626 0 1 0 0 [1,0,3,2,4,5,6]))) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1669 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,3,2])) (DN (SW 145 0 0 0 0 [0,3,2]))) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 6) (DF 5) (DF 5) (SB (SW 186 0 0 0 0 [0,1,4,3])) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,3,2])) (DG 6 0)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 1617 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,3,2])) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,3,2])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 6) (DF 5) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 1) (DN (SW 145 0 0 0 0 [0,3,2]))) (DG 4 0)) (DG 2 0)) (DL 1))) (SB (SW 186 0 0 0 0 [0,1,4,3])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 6 0) (DN (SW 955 0 1 0 0 [1,0,2,3,6]))) (DL 5))) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 6) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 955 0 1 0 0 [1,0,2,3,6])) (DG 3 1)) (DL 4))) (DL 1))) (DF 5) (DF 4) (DF 5) (DF 3) (DF 4) (DF 3) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DG 4 1) (DG 6 0)) (BP 1 (DG 4 1) (DN (SW 70 0 0 0 0 [1,0,3]))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DG 4 1) (DN (SW 70 0 0 0 0 [1,0,3]))) (DG 4 0))))) (DF 5) (DF 4) (DF 6) (DF 4) (DF 6) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5]))) (DG 3 0))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 1625 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DG 6 0)) (BP 1 (DG 3 1) (DN (SW 70 0 0 0 0 [1,0,2]))))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 6 0) (DG 3 1)) (BP 1 (DN (SW 180 1 0 0 0 [5,4,5,6])) (DG 3 1)))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 5) (DN (SW 180 1 0 0 0 [5,4,5,6]))) (DG 3 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 71 0 0 0 0 [1,0,2]))) (DG 3 0))))) (DF 4) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 180 1 0 0 0 [5,4,5,6])) (DG 3 1)) (DG 3 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 4)) (DG 3 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 686 1 0 0 0 [4,6,5,0])) (DG 3 1)) (DG 3 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 4)) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 1633 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1237 0 1 0 0 [1,0,3,4,6,5])) (DG 5 0)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1298 0 1 0 0 [1,0,2,3,6,5])) (DG 5 0)) (BP 1 (DG 6 0) (DG 6 0)))) (DL 1))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1238 0 1 0 0 [1,0,3,4,6,5])) (DG 5 0))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1299 0 1 0 0 [1,0,2,3,6,5])) (DG 5 0)))) (DL 1))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 4 1) (DR 6)) (DL 5)) (DG 2 0)))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,5,6])) (DG 6 0)) (DG 4 1)) (BS 1 (BP 1 (DN (SW 144 1 0 0 0 [3,5,6])) (DG 6 0)) (BP 1 (DG 5 0) (DG 5 0)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 72 1 0 0 0 [4,5,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)))) (DF 4) (DF 4) (DF 6) (DF 3) (DF 4) (DF 3) (DF 4) (DF 6)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 4)) (BP 1 (DN (SW 71 1 0 0 0 [5,4,6])) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 1639 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 728 1 0 0 0 [5,6,1,3])) (DR 5)) (BP 1 (DN (SW 1890 0 1 0 0 [0,1,2,3,4,5,5,6])) (DR 5))) (BS 1 (DG 4 0) (BP 1 (DN (SW 1504 0 1 0 0 [1,2,3,5,5,6])) (DR 5)))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1370 0 1 0 0 [0,2,3,4,6,5])) (DG 5 0))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 6) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1283 1 0 0 0 [4,6,5,0,2,1])) (DG 6 0)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1368 1 0 0 0 [4,5,6,0,2,1]))) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1371 0 1 0 0 [0,2,1,4,6,5])) (DG 3 1)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 993 0 1 0 0 [0,2,1,5,6])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 4) (DF 3) (DF 3) (DF 5) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 1645 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 994 0 1 0 0 [0,2,1,5,6])))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DG 5 0)) (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5]))))))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 686 0 1 0 0 [0,2,3,4])) (DR 4)) (BP 1 (DN (SW 71 1 0 0 0 [5,4,6])) (DR 4)))))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0)))))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1409 1 0 0 0 [4,5,6,0,2,1]))))))) (DF 5) (DF 5) (DF 3) (DF 3) (DF 5) (DF 4) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1409 1 0 0 0 [4,5,6,0,2,1])) (DR 4)))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5]))) (DG 3 0))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 1652 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 1 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 139 0 0 0 0 [0,2,1])) (DG 3 1))) (DG 1 0)) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 539 1 0 0 0 [4,4,6,2])) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 65 0 0 0 0 [2,1])) (DG 5 0)) (DG 4 1)) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 5) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 6) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 59 0 0 0 0 [1,2])) (DG 6 0)) (DG 4 1)) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DR 3)) (BP 1 (DN (SW 70 1 0 0 0 [4,3,6])) (DR 3)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 6) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 129 1 0 0 0 [2,3,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 129 1 0 0 0 [2,3,5])) (DG 1 1)) (BP 1 (DN (SW 1670 1 0 0 0 [2,3,5,6,4,0,0])) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 92 1 0 0 0 [1,0,4])) (DF 0) (DF 1) (DF 0)) (DF 1) (SB (SW 86 0 0 0 0 [0,2,1])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))
]
private theorem sl27_ok : checkNarSlice certNarTbl 1659 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 5) (DN (SW 573 0 1 0 0 [1,2,3,5]))) (DL 5))) (DL 1))) (SB (SW 24 0 0 0 0 [1,3])) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4)) (SB (SW 86 1 0 0 0 [0,2,3])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 884 0 1 0 0 [1,2,3,5,6])) (DG 6 0)) (DG 3 0))) (DL 1))) (DF 6) (DF 3) (DF 4) (DF 3) (SB (SW 93 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 4)) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 885 0 1 0 0 [1,2,3,5,6]))) (DG 3 0))) (DL 1))) (SB (SW 93 0 0 0 0 [0,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (SB (SW 196 1 0 0 0 [0,2,0,3])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1678 0 1 0 0 [1,0,2,4,3,5,6])) (DG 6 0)) (DL 4))) (DL 1))) (SB (SW 186 1 0 0 0 [0,1,2,3])) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 6) (DF 4) (DF 3) (DF 3) (SB (SW 196 0 0 0 0 [0,1,3,2])) (DF 4) (DF 4) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1715 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 6) (DF 5) (DF 4) (DF 4) (SB (SW 186 0 0 0 0 [0,1,3,2])) (DF 5) (DF 5) (DF 4)) (DF 2) (DF 1) (DF 0) (DF 0) (SB (SW 98 1 0 0 0 [0,2,3])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (DG 2 0)) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1209 0 1 0 0 [0,3,2,4,5,6])) (DR 6)) (DG 4 0))))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 1665 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 2 0) (DR 1)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 70 1 0 0 0 [3,4,6])) (DR 4))) (DR 1)))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 5 0)) (BP 1 (DR 3) (DN (SW 1641 1 0 0 0 [2,3,5,6,4,0,1])))) (DR 1)) (BP 0 (BS 1 (BP 1 (DR 3) (DG 4 0)) (BP 1 (DR 3) (DG 4 0))) (DR 1)))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 4) (DF 0)) (DF 5) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 4) (BP 1 (DR 3) (DG 5 0)))) (BP 0 (DR 1) (BS 1 (DL 4) (BP 1 (DR 3) (DN (SW 1671 0 1 0 0 [0,1,2,3,4,5,6]))))))) (DF 5) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1750 0 1 0 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DL 4)) (DR 1)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 2 0 0 0 0 [1,4])) (DR 1)) (DL 1)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [1,0])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 2 1) (DN (SW 998 1 0 0 0 [4,3,6,5,2]))) (BP 1 (DG 2 1) (DG 6 0)))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DN (SW 123 1 0 0 0 [0,1,4]))) (BP 1 (DR 0) (DG 4 0)))))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 6 0 0 0 0 [1,3])))
]
private theorem sl29_ok : checkNarSlice certNarTbl 1671 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1622 0 1 2 3 [0,1,2,3,4,5,6])) (DN (SW 1610 1 0 0 0 [4,5,6,0,1,3,2]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1608 0 1 0 0 [0,1,2,3,4,5,6])) (DN (SW 1609 0 1 0 0 [0,1,2,3,4,5,6]))) (DL 4))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1610 1 0 0 0 [5,4,6,0,1,3,2])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1609 0 1 0 0 [0,1,2,3,5,4,6])) (DG 3 1)) (DL 4))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DN (SW 545 1 0 0 0 [3,6,5,2]))) (DL 3)) (BS 1 (DG 5 1) (DL 3))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 189 0 0 0 0 [0,1,3,2])) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3) (DF 3) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1608 1 0 0 0 [4,3,6,5,0,1,2])) (DR 4)) (DL 3)) (BS 1 (BP 1 (DN (SW 1609 1 0 0 0 [4,3,6,5,0,1,2])) (DR 4)) (DL 3))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 89 0 0 0 0 [0,2,3])) (DN (SW 89 0 0 0 0 [0,2,3]))) (DG 4 0)) (DG 3 0)) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 89 0 0 0 0 [0,2,3])) (DG 6 0)) (DG 4 1)) (DG 3 0)) (DL 0))) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl30_ok : checkNarSlice certNarTbl 1676 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1628 0 1 2 3 [0,1,2,3,4,5,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 1 0 0 0 [5,6])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1217 0 1 0 0 [0,1,3,2,4,5])) (DG 6 0)) (DG 4 0)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 885 0 1 0 0 [1,2,3,5,6])) (DN (SW 583 0 1 0 0 [1,3,5,6]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1136 1 0 0 0 [4,5,0,1,3,2])) (DN (SW 927 0 1 0 0 [1,2,3,5,6]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 885 0 1 0 0 [1,2,3,4,6])) (DN (SW 583 0 1 0 0 [1,3,4,6]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 583 1 0 0 0 [4,5,1,2])) (DN (SW 926 0 1 0 0 [1,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1507 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0)) (DG 4 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl31_ok : checkNarSlice certNarTbl 1682 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 1) (DN (SW 1507 0 1 0 0 [1,2,3,4,5,6]))) (DG 4 0)) (DG 3 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1522 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0))) (DG 2 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1522 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1210 1 0 0 0 [4,6,5,1,3,2])) (DN (SW 1415 1 0 0 0 [4,6,5,1,3,2]))) (DL 4)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DN (SW 208 0 0 0 0 [1,4,3,2])) (DG 2 0)) (DL 0))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1523 0 1 0 0 [1,3,2,4,5,6])) (DR 4))) (DG 2 0)) (DL 0))) (DF 4) (SB (SW 30 0 0 0 0 [4,1])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1523 0 1 0 0 [1,3,2,4,5,6])) (DR 4)) (DL 4)) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1524 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0))) (DG 2 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl32_ok : checkNarSlice certNarTbl 1688 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1524 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0)) (DL 4)) (DG 2 0)) (DL 0))) (DF 5) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1527 0 1 0 0 [1,2,3,4,6,5])) (DG 5 0))) (DG 2 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1527 0 1 0 0 [1,2,3,4,6,5])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 175 1 0 0 0 [0,1,2])) (DG 2 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1646 0 1 0 0 [0,1,2,3,4,5,6])) (DG 6 0))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1173 0 1 0 0 [0,2,3,4,5,6])) (DG 6 0)))) (DL 0))) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 90 0 0 0 0 [0,1,2])) (DG 6 0))) (DG 2 0)) (DL 0))) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1206 0 1 0 0 [0,1,2,4,5,6])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1172 0 1 0 0 [0,1,2,4,5,6])) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 88 0 0 0 0 [0,3,1])) (DN (SW 84 0 0 0 0 [0,3,2]))) (DL 0)))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl33_ok : checkNarSlice certNarTbl 1695 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1142 0 1 0 0 [0,1,2,3,4,6]))) (DG 3 0))) (DL 0))) (SB (SW 133 0 0 0 0 [1,4,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (SB (SW 133 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1143 0 1 0 0 [0,1,2,3,4,6]))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 714 0 1 0 0 [1,2,3,5]))) (DG 3 0))) (DL 0))) (SB (SW 91 0 0 0 0 [1,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (SB (SW 163 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1600 0 1 2 3 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 91 0 0 0 0 [0,1,3])) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [1,0,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 1413 0 1 0 0 [0,2,3,4,5,6])) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (SB (SW 105 0 0 0 0 [0,4,3])) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,1,0,3,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 404 1 0 0 0 [5,6,2]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 1701 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 1413 0 1 0 0 [0,1,3,4,5,6])) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (SB (SW 105 0 0 0 0 [0,4,3])) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 686 0 1 0 0 [0,2,3,4])) (DR 4)) (BP 1 (DN (SW 71 1 0 0 0 [5,4,6])) (DR 4)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DG 5 0)) (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5]))))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 180 1 0 0 0 [5,4,5,6])) (DR 4)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl35_ok : checkNarSlice certNarTbl 1707 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 4)) (DG 2 0)) (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6])) (DR 4)))) (DL 0))) (DF 0) (DF 0) (SB (SW 38 1 0 0 0 [0,4])) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3]))) (DF 3) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2])) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 6 0) (DN (SW 545 0 1 0 0 [0,2,3,6]))) (DL 4))) (DL 0))) (SB (SW 144 0 0 0 0 [0,3,2])) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5)) (SB (SW 85 1 0 0 0 [0,1,3])) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [1,2])) (DG 6 0)) (DG 4 1)) (DG 2 0)) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1382 1 0 0 0 [3,4,6,5,1,2]))) (DL 4)) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1526 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 1) (DN (SW 207 0 0 0 0 [1,4,2,3]))) (DL 0))))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 1525 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 451 1 0 0 0 [6,5,1])) (DR 4)) (DL 3)) (DG 2 0)) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl36_ok : checkNarSlice certNarTbl 1714 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (DG 3 0)) (BS 1 (BP 1 (DG 3 1) (DN (SW 918 0 1 0 0 [1,2,3,5,6]))) (DG 3 0))) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 885 0 1 0 0 [1,2,3,5,6]))) (DG 3 0))) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 43 1 0 0 0 [4,6])) (DG 6 0))) (DG 2 0)) (BP 0 (BS 1 (DL 5) (BP 1 (DG 3 1) (DG 6 0))) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DG 6 0)))))) (DF 5) (DF 6) (DF 3) (DF 3) (DF 5) (DF 5) (DF 4) (DF 3)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1171 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1172 0 1 0 0 [1,2,3,4,5,6])))) (DR 1)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 6) (DF 3)) (DF 0) (DF 1) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1172 0 1 0 0 [1,2,3,4,5,6])) (DG 3 1))) (DR 1)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 84 0 0 0 0 [1,4,3])) (DR 1)) (DL 1)))) (DF 3)) (DF 0) (DF 1) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1599 0 1 0 0 [1,3,2,4,4,6,5])) (DG 5 0))) (DG 2 0)) (DL 1))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1502 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0)) (BS 1 (BP 1 (DG 3 1) (DN (SW 1493 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl37_ok : checkNarSlice certNarTbl 1721 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 1502 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1493 1 0 0 0 [4,6,5,1,3,2]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1493 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1092 0 1 0 0 [1,2,3,4,6]))) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 1) (BP 0 (DN (SW 172 0 0 0 0 [1,4,2])) (DN (SW 51 0 0 0 0 [1,3]))))))) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 1421 0 1 0 0 [0,2,3,4,5,6]))) (DG 3 0)) (BS 1 (BP 1 (DR 4) (DN (SW 746 1 0 0 0 [4,6,5,2]))) (DG 3 0))) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1513 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0)) (DG 2 0)))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DR 4) (DN (SW 1758 0 1 0 0 [0,1,2,3,4,5,6])))) (BS 1 (DG 3 0) (DG 3 0))) (BP 0 (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1543 0 1 0 0 [1,2,3,4,5,6])))) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (SB (SW 201 0 0 0 0 [4,4,1,2])) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 3) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1760 0 1 0 0 [0,2,1,3,4,6,5])) (DG 5 0)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 6) (DF 5) (DF 4) (DF 5) (DF 4) (DF 6) (DF 5)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1661 1 0 0 0 [4,6,5,0,3,2,1])) (DG 5 0))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 6) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl38_ok : checkNarSlice certNarTbl 1728 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 136 0 0 0 0 [0,2,1])) (DG 5 0)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 6) (DF 5) (DF 4) (DF 5) (DF 4) (DF 6) (DF 5)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 65 1 0 0 0 [6,5])) (DG 5 0))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 6) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 137 0 0 0 0 [0,2,1])) (DG 5 0))) (DG 1 0)) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DG 5 0))) (DG 2 0)))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (DF 4) (DF 6) (DF 3)) (DF 0) (SB (SW 42 1 0 0 0 [0,2])) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (DN (SW 668 0 1 0 0 [0,1,2,6]))))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 42 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1 1 0 0 0 [2,0]))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 6) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1701 0 1 0 0 [1,0,2,3,4,5,6])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 133 0 0 0 0 [0,4,3])) (DR 0)) (DL 1)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 133 1 0 0 0 [1,0,2])) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1702 0 1 0 0 [1,0,2,3,4,5,6])) (DG 3 1))) (DR 0)) (DL 1))) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 133 0 0 0 0 [0,4,3])) (DR 0)) (DL 1)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 1733 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 9 0 0 0 0 [1,2])) (DG 6 0)) (DG 3 0)) (DR 1)) (DL 1))) (DF 6) (DF 3) (DF 3) (DF 4) (SB (SW 193 0 0 0 0 [4,1,2,3])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 9 0 0 0 0 [1,2])) (DG 6 0))) (DR 1)) (DL 1))) (DF 4) (SB (SW 193 0 0 0 0 [4,1,2,3])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 6 0) (DG 3 1))) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1502 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1493 1 0 0 0 [4,6,5,1,3,2]))) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 1) (BP 0 (DR 1) (DN (SW 172 0 0 0 0 [1,4,2]))))))) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 4) (DN (SW 1421 0 1 0 0 [0,2,3,4,5,6]))) (DG 3 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 1513 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (SB (SW 105 1 0 0 0 [0,1,3])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1421 0 1 0 0 [0,2,3,4,5,6])) (DG 3 1)) (DG 3 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1513 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 159 1 0 0 0 [0,1,3])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl40_ok : checkNarSlice certNarTbl 1739 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 5) (DN (SW 926 0 1 0 0 [0,2,3,4,6]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 921 0 1 0 0 [0,2,3,4,5]))) (DG 3 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1714 0 1 0 0 [0,1,2,3,4,5,6]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 465 1 0 0 0 [6,5,1]))) (DL 3))) (DL 0))) (SB (SW 91 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1609 0 1 0 0 [1,0,2,3,5,4,6])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1612 0 1 0 0 [1,0,2,3,4,5,6])) (DG 6 0))) (DR 1)) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 1912 0 1 0 0 [1,1,2,3,4,4,5,6]))) (DG 3 0))) (DL 0))) (SB (SW 2 0 0 0 0 [1,4])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 0 0 0 0 [0,1,2])) (DG 6 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 5) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 1745 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 605 0 1 0 0 [0,2,3,5]))) (BP 1 (DG 3 1) (DN (SW 1329 0 1 0 0 [0,2,3,4,5,6])))) (DG 2 0)) (DL 0))) (SB (SW 98 0 0 0 0 [4,0,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1390 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0))) (DR 1)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1725 0 1 0 0 [1,1,2,3,4,5,6]))))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1384 0 1 0 0 [0,1,2,3,4,6]))) (DG 3 0))) (BP 0 (DR 0) (DG 1 0)))) (SB (SW 133 0 0 0 0 [0,4,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (SB (SW 133 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1385 0 1 0 0 [0,1,2,3,4,6]))))) (BP 0 (DR 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1588 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0))) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 5) (DF 4) (DF 6) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1269 0 1 0 0 [1,2,3,4,5,6])) (DG 3 1)) (BP 1 (DN (SW 1268 0 1 0 0 [1,2,3,4,5,6])) (DG 3 1))) (BS 1 (DG 3 0) (DG 3 0))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 105 0 0 0 0 [1,4,3])) (DG 3 0)) (DL 1)))) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 1752 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1747 1 0 0 0 [4,6,5,1,1,3,2])) (DN (SW 724 0 1 0 0 [1,2,3,6]))) (BP 1 (DN (SW 1769 0 1 0 0 [1,1,2,3,4,5,6])) (DG 6 0))) (DR 1)) (DL 1))) (DF 4) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 91 0 0 0 0 [4,1,2])) (DR 1)) (DL 1)))) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,2,1])) (DG 5 0)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 5) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 144 0 0 0 0 [0,1,2])) (DG 6 0)) (DG 3 0)) (DG 2 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1270 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 574 0 1 0 0 [1,2,3,6]))) (BP 1 (DN (SW 1267 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1390 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0)))) (DL 1))) (DF 4) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 82 0 0 0 0 [4,1,2])) (DG 3 0)) (DL 1)))) (DF 4) (DF 4) (DF 3)) (SB (SW 172 1 0 0 0 [0,1,2])) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 574 0 1 0 0 [1,2,3,6])) (DG 3 1)) (BP 1 (DG 6 0) (DG 3 1))) (BS 1 (DG 3 0) (BP 1 (DG 6 0) (DG 3 1)))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 5) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 1759 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 888 0 1 0 0 [1,2,3,4,5]))) (BP 1 (DG 3 1) (DN (SW 1700 0 1 0 0 [1,2,3,4,4,5,6])))) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 924 0 1 0 0 [1,2,3,4,5]))))) (DL 1))) (TR (D (BS 0 (BP 0 (DN (SW 82 0 0 0 0 [4,1,2])) (DG 3 0)) (DL 1)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 5) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1271 0 1 0 0 [1,2,3,4,5,6])) (DG 3 1)) (BP 1 (DG 6 0) (DG 3 1))) (BS 1 (DG 3 0) (BP 1 (DG 6 0) (DG 3 1)))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 51 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 1724 0 1 0 0 [1,1,2,3,4,5,6])) (DG 6 0)))) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 0) (SB (SW 201 1 0 0 0 [0,0,1,3])) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,2,3,4,5,6]))) (DG 3 0))) (DL 0))) (TR (D (BS 1 (BP 1 (DR 0) (DN (SW 70 1 0 0 0 [0,1,2]))) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DN (SW 71 1 0 0 0 [0,1,2]))) (DL 0))))) (SB (SW 198 0 0 0 0 [0,1,4,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 0 (D (BS 0 (BP 0 (DR 1) (DN (SW 71 0 0 0 0 [4,0,3]))) (DL 0))) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1343 0 1 0 0 [0,2,1,3,6,5])) (DG 3 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl44_ok : checkNarSlice certNarTbl 1764 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 782 1 0 0 0 [6,5,3,2])) (DN (SW 463 0 1 0 0 [2,3,5]))))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1439 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1727 0 1 0 0 [0,1,2,3,4,5,6])) (DR 4)) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1728 0 1 0 0 [0,1,2,3,4,5,6]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1406 1 0 0 0 [4,6,5,1,3,2])) (DR 4)))) (DL 0))) (DF 4) (SB (SW 105 0 0 0 0 [4,1,2])) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 832 0 1 0 0 [1,2,3,5,6])) (DR 5)) (DG 3 0)) (DR 1)) (DL 0))) (DF 5) (DF 4) (SB (SW 26 0 0 0 0 [4,1])) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 0) (SB (SW 26 1 0 0 0 [0,2])) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1512 0 1 0 0 [1,2,3,4,5,6])) (DR 4)) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl45_ok : checkNarSlice certNarTbl 1769 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1518 0 1 0 0 [1,2,3,4,5,6])) (DR 4)) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1742 0 1 0 0 [0,1,2,3,4,5,6]))) (DG 3 0)) (DR 1)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DL 5) (BP 1 (DG 3 1) (DN (SW 1090 0 1 0 0 [1,2,3,5,6]))))))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1090 0 1 0 0 [1,2,3,4,5]))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 4) (BP 1 (DN (SW 1090 1 0 0 0 [4,6,5,1,2])) (DR 4)))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3]))) (DF 3) (DF 3) (DF 3) (DF 2) (DF 4) (DF 2) (SB (SW 105 0 0 0 0 [1,3,2])) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 885 0 1 0 0 [1,2,3,5,6])) (DR 4)) (DG 3 0)) (DR 0)) (DL 1))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1071 1 0 0 0 [4,6,1,3,2]))) (BP 1 (DG 3 1) (DN (SW 954 0 1 0 0 [1,1,2,3,5])))) (DR 0)) (DL 1))) (TR (D (BS 0 (BP 0 (DN (SW 91 0 0 0 0 [4,1,2])) (DR 0)) (DL 1)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 1776 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1466 0 1 0 0 [1,2,3,4,5,6])) (DG 3 1)) (BP 1 (DG 6 0) (DG 3 1))) (DR 0)) (DL 1))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DN (SW 1148 0 1 0 0 [1,0,3,2,4,5])) (DR 2)) (BP 1 (DG 6 0) (DR 2))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 1299 1 0 0 0 [4,3,6,5,2,1])) (DR 3)) (DL 4)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1409 1 0 0 0 [4,5,6,0,2,1])) (DR 4)))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 1) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (DN (SW 70 1 0 0 0 [4,3,6])) (DG 2 1)))) (BP 0 (DG 1 0) (DG 1 0)))) (SB (SW 71 1 0 0 0 [1,0,4])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1428 0 1 0 0 [1,2,3,4,5,6]))))) (DL 1))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1486 1 0 0 0 [5,5,6,3,2,1]))))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (SB (SW 203 1 0 0 0 [2,1,0,3])) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 1783 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (DG 4 0) (BP 1 (DN (SW 1504 0 1 0 0 [1,2,3,5,5,6])) (DR 5))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 57 1 0 0 0 [1,2])) (DR 1))))) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 5 0)) (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5])))) (DR 0)))) (DF 5) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [1,0,1,2])) (DR 4)) (BP 1 (DN (SW 71 1 0 0 0 [5,4,6])) (DR 4))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5]))) (DG 3 0)) (DR 0)))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0)) (DR 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 3 1)) (BP 1 (DN (SW 966 0 1 0 0 [1,0,3,4,6])) (DG 3 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 4))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 1790 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 180 1 0 0 0 [5,4,5,6])) (DG 3 1)) (DG 3 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 4)) (DG 3 0)) (DR 0)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 686 1 0 0 0 [4,6,5,0])) (DG 3 1)) (DG 3 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 4)) (DG 3 0)) (DR 0)))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 5 0)) (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5])))) (DR 0)))) (DF 5) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 3 0) (BP 1 (DN (SW 1409 1 0 0 0 [4,5,6,0,2,1])) (DR 4))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 176 1 0 0 0 [4,6,5]))) (DG 3 0)) (DR 0)))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0)) (DG 3 0)) (DR 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl49_ok : checkNarSlice certNarTbl 1796 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1428 0 1 0 0 [0,2,3,4,5,6]))) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1428 0 1 0 0 [0,2,3,4,5,6]))) (DG 3 0))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1062 0 1 0 0 [0,2,4,6,5])) (DG 3 1)) (DG 3 0))) (BP 0 (DR 0) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1803 0 1 0 0 [0,1,2,3,4,5,6])) (DG 3 1)) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1572 1 0 0 0 [3,6,5,4,2,1]))) (DL 3))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 971 0 1 0 0 [1,0,4,5,6])) (DG 4 1)) (BP 1 (DN (SW 681 0 1 0 0 [1,0,2,5])) (DG 4 1))) (DR 0)) (BP 0 (DG 3 0) (DR 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 970 0 1 0 0 [1,0,3,4,5])) (DG 3 1)) (BP 1 (DG 6 0) (DG 3 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 126 0 0 0 0 [1,4,3])) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 1803 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1464 0 1 0 0 [0,2,1,3,6,5])) (DG 5 0))) (DR 0)) (DL 0))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1537 0 1 0 0 [0,2,3,4,5,6])) (DG 6 0)) (DG 3 0)) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 176 1 0 0 0 [0,2,3])) (DG 2 0)) (DL 0)))) (DF 0)) (DF 3) (DF 3) (SB (SW 172 0 0 0 0 [0,4,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1856 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 4) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 200 0 0 0 0 [0,1,3,2])) (DG 2 0))))) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 1) (BP 1 (DN (SW 175 1 0 0 0 [0,1,3])) (DG 3 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1857 0 1 0 0 [1,0,2,3,5,4,6])) (DG 3 1))) (DG 2 0)))) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 200 0 0 0 0 [0,1,3,2])) (DG 2 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 1) (BP 1 (DN (SW 202 1 0 0 0 [0,0,1,3])) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DL 4) (BP 1 (DN (SW 1108 1 0 0 0 [3,6,5,1,2])) (DR 4)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DR 5) (DN (SW 1162 0 1 0 0 [0,1,2,3,5,6]))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 1810 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (DL 3) (BP 1 (DN (SW 1162 1 0 0 0 [3,4,6,5,1,2])) (DR 3)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1527 1 0 0 0 [4,6,5,0,2,1])) (DG 6 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (SB (SW 172 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1210 0 1 0 0 [0,1,2,4,6,5])) (DG 5 0))) (BS 1 (DG 2 0) (BP 1 (DN (SW 1415 0 1 0 0 [0,1,2,4,6,5])) (DG 5 0)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 6) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1831 0 1 0 0 [1,0,2,4,3,5,6])) (DG 6 0))) (DR 0)))) (DF 0) (SB (SW 204 1 0 0 0 [0,1,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 170 0 0 0 0 [0,3,2])) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DG 4 1) (DN (SW 1094 0 1 0 0 [1,3,2,4,6])))) (DG 2 0)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1832 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 4) (DF 3) (SB (SW 204 0 1 2 3 [0,1,2,3])) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 172 1 0 0 0 [1,0,3])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1840 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 1816 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1102 0 1 0 0 [1,2,3,6,5])) (DG 5 0))) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1841 0 1 0 0 [1,0,2,3,4,5,6])))) (DG 2 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DR 5) (DN (SW 1162 0 1 0 0 [0,1,2,3,5,6]))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 1) (BS 1 (DL 3) (BP 1 (DN (SW 1162 1 0 0 0 [3,4,6,5,1,2])) (DR 3)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1533 0 1 0 0 [0,2,1,3,6,5])) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 176 1 0 0 0 [4,6,5])) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 771 1 0 0 0 [5,6,2,1])))) (DG 1 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 202 1 0 0 0 [5,5,4,6])) (DG 3 1))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 1823 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DL 3) (BP 1 (DN (SW 1117 0 1 0 0 [0,2,3,5,6])) (DG 6 0)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)) (DF 3) (SB (SW 202 0 0 0 0 [3,0,1,2])) (DF 3) (DF 3) (DF 3) (DF 4) (DF 6) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1118 0 1 0 0 [0,2,3,4,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (SB (SW 205 0 0 0 0 [0,1,3,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 1527 1 0 0 0 [4,6,5,0,3,2])) (DG 6 0))) (DG 2 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 175 0 0 0 0 [4,0,2])) (DG 2 0))))) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1210 0 1 0 0 [1,2,3,4,6,5])) (DG 5 0))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1415 0 1 0 0 [1,2,3,4,6,5])) (DG 5 0)))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1522 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0))) (DG 2 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1522 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0)) (DG 4 0)) (DG 2 0)))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1524 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0))) (DG 2 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 1831 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1524 0 1 0 0 [1,3,2,4,6,5])) (DG 5 0)) (DL 4)) (DG 2 0)))) (DF 5) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1525 0 1 0 0 [1,2,3,4,5,6])) (DN (SW 1526 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1526 1 0 0 0 [4,6,5,1,3,2])) (DN (SW 1530 0 1 0 0 [1,2,3,4,5,6]))) (DG 3 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 207 0 0 0 0 [1,4,2,3])) (DN (SW 53 0 0 0 0 [1,3]))))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1821 0 1 0 0 [0,1,2,3,4,5,6])) (DN (SW 1819 1 0 0 0 [4,5,6,0,1,3,2])))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1491 0 1 0 0 [0,1,2,3,4,6])) (DN (SW 1092 0 1 0 0 [0,2,3,4,6]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1819 1 0 0 0 [5,4,6,0,1,3,2])) (DG 3 1))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1092 0 1 0 0 [0,2,3,5,6])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 204 0 0 0 0 [0,1,2,3])) (DN (SW 51 0 0 0 0 [0,3])))))) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1118 0 1 0 0 [1,2,3,5,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 1838 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1117 1 0 0 0 [5,6,1,3,2])))) (DG 2 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1507 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0))) (DG 3 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1820 0 1 0 0 [0,1,2,3,4,5,6])) (DG 4 1))) (DG 3 0)))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1498 0 1 0 0 [0,2,1,3,5,6])) (DN (SW 1501 0 1 0 0 [0,2,1,3,5,6])))) (DG 1 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 173 0 0 0 0 [0,1,2])) (DG 6 0))) (DG 2 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 1115 1 0 0 0 [3,4,6,5,1])))) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (DN (SW 54 1 0 0 0 [2,3])))))) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 2) (BP 1 (DN (SW 1089 1 0 0 0 [3,6,5,4,0])) (DG 5 0))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 0) (SB (SW 207 1 0 0 0 [1,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 6) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 1843 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1842 0 1 0 0 [1,0,2,3,5,4,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1843 0 1 0 0 [1,0,2,3,5,4,6])) (DG 3 1))) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1860 1 0 0 0 [3,4,6,5,0,1,2])) (DR 3))) (DG 2 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1861 0 1 0 0 [0,1,2,3,4,5,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1213 0 1 0 0 [0,2,1,3,6,5])) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1114 0 1 0 0 [0,2,3,4,6])) (DG 3 1))) (DR 0)))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1118 0 1 0 0 [1,2,3,5,6])) (DG 6 0))) (DG 2 0)))) (DF 3) (SB (SW 200 0 0 0 0 [1,0,3,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 6) (DF 3)) (DF 0) (SB (SW 175 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 3 1) (DN (SW 1117 1 0 0 0 [5,6,1,3,2])))) (DG 2 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 202 1 0 0 0 [0,0,2,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 1850 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 641 1 0 0 0 [3,6,4,1])) (DG 2 1)) (BP 1 (DN (SW 218 1 0 0 0 [6,2])) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DN (SW 746 1 0 0 0 [3,5,4,1])) (DG 2 1)))) (BP 0 (BS 1 (BP 1 (DN (SW 1422 1 0 0 0 [3,6,4,0,2,1])) (DG 6 0)) (BP 1 (DN (SW 1098 1 0 0 0 [3,5,6,4,1])) (DG 5 0))) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (BP 0 (DN (SW 49 0 0 0 0 [3,1])) (DG 1 0))))) (DF 2) (DF 3) (DF 2)) (DF 1) (SB (SW 176 1 0 0 0 [0,2,4])) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,1,4])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DR 4) (DN (SW 1864 0 1 0 0 [0,1,2,3,4,5,6]))))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1814 1 0 0 0 [5,4,6,0,1,3,2])) (DG 6 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1812 0 1 0 0 [1,0,2,3,5,4,6])) (DN (SW 1813 0 1 0 0 [1,0,2,3,5,4,6])))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1487 1 0 0 0 [5,6,1,0,3,2])) (DN (SW 1092 0 1 0 0 [1,2,3,5,6]))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1090 0 1 0 0 [1,2,3,5,6])) (DR 5))) (DR 1)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (SB (SW 201 0 0 0 0 [1,1,4,3])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 1858 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 149 1 0 0 0 [3,3,6]))) (DG 2 0)) (DR 1)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])) (DF 0)) (DF 3) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2) (DF 2) (DF 6)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 3 1)) (BP 1 (DN (SW 307 0 1 0 0 [1,4,5])) (DG 3 1))) (BS 1 (DG 3 0) (DG 3 0))))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [2,3,6])) (DG 3 1)) (BP 1 (DN (SW 218 1 0 0 0 [6,3])) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 400 0 1 0 0 [0,2,3])) (DG 6 0)) (BP 1 (DN (SW 1098 0 1 0 0 [0,1,2,3,5])) (DG 5 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DG 2 0)) (BP 0 (DN (SW 66 0 0 0 0 [2,3])) (DG 1 0))))) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 175 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 496 0 1 0 0 [2,3,6])) (DG 3 1)) (BP 1 (DN (SW 218 1 0 0 0 [6,3])) (DG 3 1))) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DN (SW 218 0 1 0 0 [2,4])) (DG 6 0)) (BP 1 (DN (SW 1098 0 1 0 0 [0,1,2,3,5])) (DG 5 0))) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DN (SW 49 1 0 0 0 [0,2])) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 176 0 0 0 0 [4,3,2])) (DF 3) (DF 3) (SB (SW 175 0 0 0 0 [4,0,2])) (DF 3) (DF 5) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1507 0 1 0 0 [1,2,3,4,5,6])) (DG 6 0)) (DG 4 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 1863 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 1) (DN (SW 1507 0 1 0 0 [1,2,3,4,5,6]))) (DG 4 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DN (SW 1506 1 0 0 0 [3,5,6,4,1,2])) (DG 6 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1272 0 1 0 0 [0,2,1,3,6,5]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 7 0) (DN (SW 1739 1 0 0 0 [5,4,7,6,1,3,2]))) (DG 3 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 7 0) (DN (SW 1908 0 1 0 0 [1,0,2,3,4,5,6,7])))) (DG 2 0)) (DL 1))) (DF 4) (DF 7) (DF 3) (DF 3) (DF 4) (DF 4) (DF 7) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DN (SW 1740 0 1 0 0 [1,0,2,3,5,6,7])) (DG 7 0)))) (DL 1))) (DF 4) (DF 7) (DF 3) (DF 3) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DG 2 0) (DN (SW 193 0 0 0 0 [4,0,2,3]))) (DL 1)))) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 129 1 0 0 0 [3,4,6])) (DG 2 1)) (BP 1 (DN (SW 1670 1 0 0 0 [3,4,6,7,5,0,1])) (DG 2 1))) (DR 1)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 2) (SB (SW 181 0 0 0 0 [0,1,3,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))
]
private theorem sl60_ok : checkNarSlice certNarTbl 1868 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (DN (SW 1593 1 0 0 0 [3,4,6,7,5,0,1])))) (DR 1)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 1)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 287 0 1 0 0 [1,3,7])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 843 1 0 0 0 [4,5,7,6,2])) (DG 3 1)) (DG 3 0))) (BP 0 (BS 1 (BP 1 (DN (SW 743 0 1 0 0 [1,2,3,7])) (DG 3 1)) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [1,0,4])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1912 0 1 0 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DG 3 1)) (DG 3 0))))) (SB (SW 2 0 0 0 0 [0,4])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1572 1 0 0 0 [4,7,6,5,2,1]))) (DG 3 0))) (BP 0 (DR 0) (DG 2 0)))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1883 0 1 0 0 [1,0,3,2,4,5,6,7])) (DG 7 0)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1627 0 1 0 0 [1,0,3,2,4,6,5])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 6) (DF 4) (DF 4) (SB (SW 88 0 0 0 0 [0,5,2])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 1875 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1884 0 1 0 0 [1,0,3,2,4,5,6,7])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 88 0 0 0 0 [0,5,2])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1183 0 1 0 0 [1,0,3,5,7,6])) (DG 6 0))) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 145 0 0 0 0 [0,3,2])) (DG 7 0)) (DG 4 0)) (DG 2 0)) (DL 1))) (DF 5) (DF 7) (DF 5) (DF 5) (SB (SW 98 0 0 0 0 [5,1,3])) (DF 5) (DF 7) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 1) (DN (SW 145 0 0 0 0 [0,3,2]))) (DG 4 0)) (DG 2 0)) (DL 1))) (SB (SW 98 0 0 0 0 [5,1,3])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 7 0) (DG 6 0)) (BP 1 (DG 7 0) (DN (SW 686 1 0 0 0 [4,7,5,0]))))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DG 6 0)) (BP 1 (DG 3 1) (DN (SW 71 0 0 0 0 [1,0,2]))))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 7) (DF 4) (DF 4) (DF 6) (DF 4) (DF 7) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 6 0) (DG 3 1)) (BP 1 (DN (SW 686 1 0 0 0 [4,7,5,0])) (DG 3 1)))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 71 0 0 0 0 [1,0,2])) (DR 4)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 7) (DF 4))
]
private theorem sl62_ok : checkNarSlice certNarTbl 1881 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DG 7 0) (DN (SW 686 1 0 0 0 [4,7,5,0]))) (DG 3 0))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 71 0 0 0 0 [1,0,2]))) (DG 3 0))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 3) (DF 7) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 698 1 0 0 0 [5,7,6,3])) (DG 3 1)) (DG 3 0)) (DR 1)) (BP 0 (BS 1 (BP 1 (DN (SW 404 1 0 0 0 [5,6,2])) (DN (SW 407 0 1 0 0 [1,3,5]))) (DG 3 0)) (DR 1)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,2])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1298 1 0 0 0 [5,4,7,6,2,1])) (DG 3 1)) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 6) (BP 1 (DR 5) (DN (SW 1660 0 1 0 0 [1,2,3,4,6,5,7])))) (DG 3 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (SB (SW 57 1 0 0 0 [2,3])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (BP 1 (DR 5) (DN (SW 1232 0 1 0 0 [0,1,2,3,4,5]))) (DG 4 0)) (DR 1)))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (SB (SW 197 1 0 0 0 [0,1,2,3])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 7 0)) (DG 3 0)) (BS 1 (BP 1 (DG 3 1) (DG 7 0)) (BP 1 (DG 3 1) (DN (SW 1149 1 0 0 0 [5,4,7,6,0,2]))))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 4 0)) (BP 1 (DR 0) (DN (SW 71 1 0 0 0 [0,1,3]))))))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 7))
]
private theorem sl63_ok : checkNarSlice certNarTbl 1887 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1601 1 0 0 0 [4,5,7,6,1,3,2])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 3 0 0 0 0 [1,4])) (DR 1)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1615 0 1 0 0 [1,2,3,4,5,6,7])) (DG 3 1)) (DL 4)) (DR 1)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 84 0 0 0 0 [1,4,3])) (DR 1)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1882 0 1 0 0 [0,1,2,3,4,5,6,7])) (DG 7 0))) (BS 1 (DL 4) (BP 1 (DN (SW 1612 0 1 0 0 [0,1,3,4,5,6,7])) (DG 7 0)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 4 1) (DN (SW 1507 0 1 0 0 [1,2,3,4,6,7])))) (DG 3 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1846 0 1 0 0 [1,2,3,4,5,6,7])) (DG 7 0)) (DG 4 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 1) (DN (SW 1846 0 1 0 0 [1,2,3,4,5,6,7]))) (DG 4 0)) (DG 3 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl64_ok : checkNarSlice certNarTbl 1893 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1506 1 0 0 0 [4,6,7,5,1,2]))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1849 0 1 0 0 [1,2,3,4,5,6,7]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DN (SW 172 1 0 0 0 [1,0,4]))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 404 0 1 0 0 [1,3,7])) (DG 3 1))) (BS 1 (DG 3 0) (BP 1 (DN (SW 407 1 0 0 0 [5,6,1])) (DG 3 1)))) (DL 0))) (DF 3) (SB (SW 30 0 0 0 0 [4,1])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1875 0 1 0 0 [0,1,2,3,4,5,7,6])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1877 0 1 0 0 [0,1,2,3,4,5,6,7])) (DG 3 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 2 0 0 0 0 [0,4])) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [2,0])) (DR 0)) (DL 1))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 451 1 0 0 0 [7,6,2])) (DG 3 1)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 328 0 1 0 0 [1,3,5])) (DG 3 1)) (DL 4))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 82 1 0 0 0 [0,1,4])) (DF 0) (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 3))
]
private theorem sl65_ok : checkNarSlice certNarTbl 1899 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 5) (DG 7 0)) (BP 1 (DR 5) (DN (SW 998 0 1 0 0 [1,0,2,3,6]))))) (BP 0 (DR 1) (DG 2 0)))) (DF 4) (DF 5) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 7)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (SB (SW 40 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 135 0 0 0 0 [0,1,2])) (DG 7 0)) (DG 3 0)) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 7 0)) (DG 3 0)) (BS 1 (BP 1 (DG 3 1) (DG 7 0)) (BP 1 (DG 3 1) (DN (SW 1149 0 1 0 0 [1,0,2,3,4,7]))))))) (DF 4) (SB (SW 7 0 0 0 0 [4,2])) (DF 5) (DF 4) (DF 7) (DF 4) (DF 5) (DF 7)) (DF 0) (SB (SW 7 1 0 0 0 [0,4])) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 5) (DN (SW 1355 0 1 0 0 [1,2,3,5,6,7]))) (BP 1 (DR 5) (DN (SW 1421 0 1 0 0 [0,2,3,5,6,7])))) (BS 1 (DG 3 0) (BP 1 (DR 5) (DN (SW 746 1 0 0 0 [5,7,6,2]))))) (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1421 1 0 0 0 [4,7,6,1,3,2]))) (BP 1 (DG 3 1) (DN (SW 1513 0 1 0 0 [1,2,3,5,6,7])))) (DG 2 0)))) (SB (SW 209 0 0 0 0 [1,4,1,3,2])) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 199 1 0 0 0 [2,0,0,4])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 137 0 0 0 0 [0,2,1])) (DG 6 0)) (DG 3 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 3 1) (DG 6 0)) (DG 3 0)) (DG 2 0)))) (DF 4) (SB (SW 7 0 0 0 0 [4,1])) (DF 6) (DF 4) (DF 6) (DF 4) (DF 7) (DF 6)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl66_ok : checkNarSlice certNarTbl 1904 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 43 1 0 0 0 [4,7])) (DG 3 1))) (DG 2 0)) (DL 1))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 6) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (BP 1 (DR 5) (DN (SW 1355 0 1 0 0 [1,2,3,5,6,7]))) (BP 1 (DR 5) (DN (SW 1421 0 1 0 0 [0,2,3,5,6,7]))))) (BP 0 (DR 1) (BS 1 (BP 1 (DG 3 1) (DN (SW 1421 1 0 0 0 [4,7,6,1,3,2]))) (BP 1 (DG 3 1) (DN (SW 1513 0 1 0 0 [1,2,3,5,6,7]))))))) (SB (SW 185 0 0 0 0 [4,1,3,2])) (DF 5) (DF 5) (DF 4) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 185 1 0 0 0 [0,2,3,4])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DR 5) (DN (SW 1758 0 1 0 0 [0,1,2,3,5,6,7]))))) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DG 3 1) (DN (SW 1543 0 1 0 0 [1,2,3,5,6,7]))))))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4) (SB (SW 199 0 0 0 0 [1,4,4,2])) (DF 5) (DF 3)) (SB (SW 42 1 0 0 0 [2,3])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 1758 0 1 0 0 [0,1,2,3,5,6,7])) (DG 3 1)))) (BP 0 (DR 1) (BS 1 (DG 3 0) (BP 1 (DN (SW 1543 0 1 0 0 [1,2,3,5,6,7])) (DN (SW 1121 0 1 0 0 [1,2,3,5,7]))))))) (DF 3) (SB (SW 199 0 0 0 0 [1,4,4,2])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 6) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl67_ok : checkNarSlice certNarTbl 1908 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 885 0 1 0 0 [1,2,3,5,7])) (DN (SW 583 0 1 0 0 [1,3,4,7]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 583 1 0 0 0 [5,6,0,2])) (DN (SW 926 0 1 0 0 [0,2,3,4,6]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1272 1 0 0 0 [4,7,6,5,2,1]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1871 0 1 0 0 [1,0,2,3,5,4,6,7])) (DG 7 0)) (DG 3 0)) (BS 1 (BP 1 (DN (SW 1144 1 0 0 0 [5,4,7,6,0,3])) (DG 7 0)) (DL 5))) (DL 1))) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1872 0 1 0 0 [1,0,2,3,5,4,6,7])) (DG 7 0))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1218 0 1 0 0 [1,0,3,5,6,7])) (DG 7 0)))) (DL 1))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 5) (DF 4) (DF 7) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1873 0 1 0 0 [1,0,2,3,5,4,6,7])) (DN (SW 1589 0 1 0 0 [1,0,2,3,5,4,6])))) (DG 2 0)) (DL 1))) (DF 4) (DF 5) (DF 3) (DF 3) (DF 5) (DF 4) (DF 7) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1225 1 0 0 0 [4,5,7,6,1,2])) (DN (SW 842 1 0 0 0 [4,5,6,1,2])))) (DR 1)) (DL 1))) (DF 5) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 7) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 1912 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1266 1 0 0 0 [5,7,6,1,3,2])) (DN (SW 722 0 1 0 0 [1,2,3,7]))) (DG 3 0)) (DR 1)) (DL 1))) (SB (SW 84 0 0 0 0 [4,1,2])) (DF 3) (DF 3) (DF 5) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 883 1 0 0 0 [5,7,6,1,2])) (DN (SW 688 0 1 0 0 [1,2,3,7]))) (DL 5)) (DR 1)) (DL 1))) (SB (SW 38 0 0 0 0 [1,3])) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1264 0 1 0 0 [1,2,3,5,6,7])) (DN (SW 883 0 1 0 0 [1,2,3,5,7]))) (DG 3 0)) (BS 1 (BP 1 (DN (SW 883 1 0 0 0 [5,7,6,1,2])) (DN (SW 688 0 1 0 0 [1,2,3,7]))) (DL 5))) (DL 1))) (SB (SW 88 0 0 0 0 [4,1,3])) (DF 5) (DF 4) (DF 5) (DF 5) (DF 5) (DF 5) (DF 4)) (SB (SW 88 1 0 0 0 [0,2,3])) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 1) (DN (SW 1265 0 1 0 0 [1,2,3,5,6,7]))) (DG 3 0)) (BS 1 (BP 1 (DG 3 1) (DN (SW 607 0 1 0 0 [1,2,5,6]))) (DL 5))) (DL 1))) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 82 0 0 0 0 [4,1,2])) (DG 3 0)) (DL 1)))) (DF 3) (DF 5) (DF 3) (DF 4)) (SB (SW 39 1 0 0 0 [2,3])) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1517 0 1 0 0 [1,2,3,5,6,7])) (DR 5)) (DG 3 0)) (DR 1)) (DL 0))) (DF 5) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 1918 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 7 0) (DN (SW 960 0 1 0 0 [0,2,1,3,7]))) (DL 4))) (DL 0))) (SB (SW 72 0 0 0 0 [4,3,2])) (DF 4) (DF 7) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,2]))) (SB (SW 72 1 0 0 0 [0,2,4])) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 3 0) (BP 1 (DG 7 0) (DN (SW 1342 0 1 0 0 [0,2,1,3,4,7]))))) (DL 0))) (DF 6) (DF 6) (DF 3) (DF 3) (DF 6) (DF 4) (DF 6) (DF 3)) (SB (SW 59 1 0 0 0 [2,4])) (DF 0) (DF 2) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (DR 1) (BS 1 (DL 5) (BP 1 (DG 3 1) (DN (SW 1428 0 1 0 0 [1,2,3,5,6,7]))))))) (DF 5) (DF 5) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 5)) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (DN (SW 1428 0 1 0 0 [0,2,3,4,5,7])) (DG 6 0))) (DG 1 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1428 0 1 0 0 [0,2,3,4,5,7])) (DG 6 0)) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DG 6 0)) (BP 1 (DG 3 1) (DN (SW 1428 0 1 0 0 [0,2,3,4,5,7]))))))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 1) (DN (SW 1691 0 1 0 0 [0,1,2,3,5,6,7]))) (DG 4 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 1923 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1926 0 1 0 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 1) (DN (SW 1927 0 1 0 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 971 1 0 0 0 [6,5,7,0,2])) (DG 4 1)) (BP 1 (DN (SW 643 0 1 0 0 [1,5,6,7])) (DG 4 1))) (DR 0)) (BP 0 (DG 3 0) (DR 0)))) (DF 4) (DF 6) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1673 1 0 0 0 [4,4,7,0,1,3,2])) (DR 4))) (DR 0)))) (DF 3) (SB (SW 71 0 0 0 0 [4,0,3])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 0) (SB (SW 71 1 0 0 0 [0,1,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 7 0) (DN (SW 1408 1 0 0 0 [4,5,7,6,1,2])))) (DG 2 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 1) (BP 1 (DG 4 0) (DG 3 0))))) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 4) (DF 3) (DF 7) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1500 0 1 0 0 [1,3,2,4,6,7])) (DG 4 1))) (DG 2 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 172 0 0 0 0 [1,5,3])) (DG 2 0))))) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 1930 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1501 0 1 0 0 [1,3,2,4,6,7])) (DG 4 1))) (DG 2 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 172 0 0 0 0 [1,5,3])) (DG 2 0))))) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1095 0 1 0 0 [1,3,2,4,6])) (DG 4 1))) (DG 2 0)))) (DF 4) (SB (SW 172 0 0 0 0 [0,5,2])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 1525 0 1 0 0 [1,2,3,5,6,7])) (DN (SW 1526 0 1 0 0 [1,2,3,5,6,7])))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1526 1 0 0 0 [5,7,6,1,3,2])) (DN (SW 1530 0 1 0 0 [1,2,3,5,6,7]))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DG 4 1) (DN (SW 1507 0 1 0 0 [1,2,3,4,6,7])))) (DG 3 0)))) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1506 0 1 0 0 [1,2,3,4,6,7])) (DN (SW 1937 0 1 0 0 [0,1,2,3,4,5,6,7])))) (DG 3 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1846 0 1 0 0 [1,2,3,4,5,6,7])) (DG 7 0))) (DG 3 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 7) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 1936 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 7 0) (DG 7 0)) (BP 1 (DN (SW 1525 0 1 0 0 [1,2,4,5,6,7])) (DN (SW 1526 0 1 0 0 [1,2,4,5,6,7])))) (DG 3 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 7) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1937 0 1 0 0 [0,1,2,3,4,5,6,7])) (DG 4 1))) (DG 3 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 172 0 0 0 0 [0,5,2])) (DG 3 0))))) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 7 0) (DG 4 1)) (BP 1 (DN (SW 1526 0 1 0 0 [1,2,4,5,6,7])) (DG 4 1))) (DG 3 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (DL 0) (BP 0 (DN (SW 172 0 0 0 0 [0,5,2])) (DG 3 0))))) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DG 4 1) (DN (SW 1935 0 1 0 0 [0,1,2,3,4,5,6,7])))) (DG 3 0)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 5) (BP 1 (DG 4 1) (DN (SW 1936 0 1 0 0 [0,1,2,3,4,5,6,7])))) (DG 3 0)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 1507 0 1 0 0 [1,2,3,4,6,7])) (DG 7 0)) (DG 4 0)) (DG 3 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DL 5) (BP 1 (DG 4 1) (DN (SW 1507 0 1 0 0 [1,2,3,4,6,7]))))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 1942 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1507 0 1 0 0 [1,2,3,4,6,7])) (DG 7 0)) (DG 4 0))))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DN (SW 1507 1 0 0 0 [4,6,7,5,1,2]))) (DL 3))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (DL 1) (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1934 0 1 0 0 [1,0,2,3,5,4,6,7])) (DG 7 0))) (BS 1 (DG 3 0) (BP 1 (DN (SW 1485 1 0 0 0 [5,4,7,6,1,0])) (DG 7 0)))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 7) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 1846 1 0 0 0 [4,6,7,5,0,2,1]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 1) (DN (SW 1506 0 1 0 0 [1,2,3,4,6,7]))) (DG 4 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 1) (DN (SW 1846 0 1 0 0 [1,2,3,4,5,6,7]))) (DG 4 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1506 1 0 0 0 [4,6,7,5,1,2])) (DG 7 0)) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1849 0 1 0 0 [1,2,3,4,5,6,7])) (DG 7 0)) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DN (SW 172 1 0 0 0 [1,0,4])) (DG 5 0)) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7))
]
private theorem sl74_ok : checkNarSlice certNarTbl 1949 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 1507 0 1 0 0 [1,2,3,4,7,8])) (DG 8 0))) (DG 3 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 6) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 1) (DN (SW 1507 0 1 0 0 [1,2,3,4,7,8]))) (DG 4 0)) (DG 3 0)))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DR 4) (DN (SW 1507 1 0 0 0 [5,7,8,6,2,3])))) (DG 3 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DR 4) (DN (SW 1507 1 0 0 0 [5,7,8,6,2,3]))) (DL 4)) (DG 3 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 1) (DN (SW 1507 0 1 0 0 [1,2,3,4,7,8]))) (DG 4 0))))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 215 1 2 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 1956 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 215 1 2 0 0 [0,1])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))))) (SB (SW 222 0 1 0 0 [1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 1 0 0 0 0 [1,0])) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 1 0 0 0 0 [1,0])))
]
private theorem sl76_ok : checkNarSlice certNarTbl 1963 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 1) (DG 1 1))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 33 0 0 0 0 [0,1])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 1971 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (DG 0 0)) (BP 0 (BS 1 (DG 1 1) (DG 1 1)) (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DG 1 1))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 398 0 1 0 0 [2,0,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DG 1 1)) (DG 0 0)))) (SB (SW 21 0 0 0 0 [1,0])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 0) (DG 1 0)) (DG 1 1))))) (SB (SW 5 0 0 0 0 [1,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 2 0) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 2 0) (DG 1 1)) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 268 2 0 0 0 [1,2,0])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (SB (SW 219 2 1 0 0 [2,1])) (DF 2) (DF 0) (DF 0) (SB (SW 342 1 2 0 0 [0,1,2])) (DF 2) (DF 2) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 1980 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (SB (SW 293 1 2 0 0 [0,2,1])) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (SB (SW 283 1 2 0 0 [0,2,1])) (DF 0) (DF 1) (DF 0) (SB (SW 283 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 293 1 2 0 0 [0,2,1])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 310 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 294 1 2 0 0 [0,2,1])) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 1987 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 365 1 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 375 1 2 0 0 [0,1,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 285 1 2 0 0 [0,2,1])) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 1991 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 321 1 2 0 0 [0,1,2])) (DF 0) (DF 0) (SB (SW 388 1 2 0 0 [0,1,2])) (SB (SW 448 1 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (DG 0 1)) (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 1) (DG 1 1)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (BS 2 (DG 1 1) (DG 1 1))) (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (BS 2 (DG 1 1) (DG 1 1)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 1) (DG 1 1)) (BS 2 (BP 2 (DG 1 0) (DG 1 0)) (DG 1 1))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 259 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 259 0 1 0 0 [1,0,2]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (DG 0 1)) (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 1) (DG 2 1)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (BS 2 (DG 1 1) (DG 1 1))) (BP 1 (BS 2 (DG 1 1) (DG 1 1)) (BS 2 (DG 1 1) (DG 1 1)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 1) (DG 2 1)) (BS 2 (DG 1 1) (BP 2 (DG 1 0) (DG 1 0)))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 1) (DL 1)) (DG 0 1)) (BP 1 (BS 2 (DG 1 1) (DL 1)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 1) (DL 1)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 1) (DL 1)) (BS 2 (DG 1 1) (DL 1))) (BP 1 (BS 2 (DG 1 1) (DL 1)) (BS 2 (DG 1 1) (DL 1)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 1) (DL 1)) (BS 2 (BP 2 (DG 1 0) (DG 1 0)) (DL 1))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 259 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (SB (SW 259 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 1995 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (BP 2 (DG 2 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (BP 2 (DG 2 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 2 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (DG 2 0))))))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 330 2 1 0 0 [1,0,2])) (DF 1) (DF 0) (DF 0) (SB (SW 330 2 1 0 0 [1,0,2])) (DF 0) (DF 1) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 1999 sl82 = true := rfl

theorem nar_part3_ok : ∀ i, 1500 ≤ i → i < 2000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 1745
  · 
    by_cases h1 : i < 1610
    · 
      by_cases h2 : i < 1554
      · 
        by_cases h3 : i < 1534
        · 
          by_cases h4 : i < 1513
          · 
            by_cases h5 : i < 1507
            · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 1507; omega)
            · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 1513; omega)
          · 
            by_cases h6 : i < 1519
            · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 1519; omega)
            · 
              by_cases h7 : i < 1527
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 1527; omega)
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 1534; omega)
        · 
          by_cases h8 : i < 1542
          · 
            by_cases h9 : i < 1537
            · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 1537; omega)
            · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 1542; omega)
          · 
            by_cases h10 : i < 1547
            · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 1547; omega)
            · 
              by_cases h11 : i < 1551
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 1551; omega)
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 1554; omega)
      · 
        by_cases h12 : i < 1583
        · 
          by_cases h13 : i < 1565
          · 
            by_cases h14 : i < 1559
            · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 1559; omega)
            · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 1565; omega)
          · 
            by_cases h15 : i < 1572
            · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 1572; omega)
            · 
              by_cases h16 : i < 1577
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 1577; omega)
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 1583; omega)
        · 
          by_cases h17 : i < 1595
          · 
            by_cases h18 : i < 1590
            · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 1590; omega)
            · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 1595; omega)
          · 
            by_cases h19 : i < 1598
            · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 1598; omega)
            · 
              by_cases h20 : i < 1604
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 1604; omega)
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 1610; omega)
    · 
      by_cases h21 : i < 1676
      · 
        by_cases h22 : i < 1645
        · 
          by_cases h23 : i < 1625
          · 
            by_cases h24 : i < 1617
            · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 1617; omega)
            · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 1625; omega)
          · 
            by_cases h25 : i < 1633
            · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 1633; omega)
            · 
              by_cases h26 : i < 1639
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 1639; omega)
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 1645; omega)
        · 
          by_cases h27 : i < 1659
          · 
            by_cases h28 : i < 1652
            · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 1652; omega)
            · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 1659; omega)
          · 
            by_cases h29 : i < 1665
            · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 1665; omega)
            · 
              by_cases h30 : i < 1671
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 1671; omega)
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 1676; omega)
      · 
        by_cases h31 : i < 1707
        · 
          by_cases h32 : i < 1688
          · 
            by_cases h33 : i < 1682
            · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 1682; omega)
            · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 1688; omega)
          · 
            by_cases h34 : i < 1695
            · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 1695; omega)
            · 
              by_cases h35 : i < 1701
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 1701; omega)
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 1707; omega)
        · 
          by_cases h36 : i < 1728
          · 
            by_cases h37 : i < 1714
            · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 1714; omega)
            · 
              by_cases h38 : i < 1721
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 1721; omega)
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 1728; omega)
          · 
            by_cases h39 : i < 1733
            · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 1733; omega)
            · 
              by_cases h40 : i < 1739
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 1739; omega)
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 1745; omega)
  · 
    by_cases h41 : i < 1881
    · 
      by_cases h42 : i < 1810
      · 
        by_cases h43 : i < 1776
        · 
          by_cases h44 : i < 1759
          · 
            by_cases h45 : i < 1752
            · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 1752; omega)
            · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 1759; omega)
          · 
            by_cases h46 : i < 1764
            · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 1764; omega)
            · 
              by_cases h47 : i < 1769
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 1769; omega)
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 1776; omega)
        · 
          by_cases h48 : i < 1790
          · 
            by_cases h49 : i < 1783
            · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 1783; omega)
            · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 1790; omega)
          · 
            by_cases h50 : i < 1796
            · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 1796; omega)
            · 
              by_cases h51 : i < 1803
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 1803; omega)
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 1810; omega)
      · 
        by_cases h52 : i < 1843
        · 
          by_cases h53 : i < 1823
          · 
            by_cases h54 : i < 1816
            · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 1816; omega)
            · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 1823; omega)
          · 
            by_cases h55 : i < 1831
            · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 1831; omega)
            · 
              by_cases h56 : i < 1838
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 1838; omega)
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 1843; omega)
        · 
          by_cases h57 : i < 1863
          · 
            by_cases h58 : i < 1850
            · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 1850; omega)
            · 
              by_cases h59 : i < 1858
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 1858; omega)
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 1863; omega)
          · 
            by_cases h60 : i < 1868
            · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 1868; omega)
            · 
              by_cases h61 : i < 1875
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 1875; omega)
              · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 1881; omega)
    · 
      by_cases h62 : i < 1936
      · 
        by_cases h63 : i < 1908
        · 
          by_cases h64 : i < 1893
          · 
            by_cases h65 : i < 1887
            · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 1887; omega)
            · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 1893; omega)
          · 
            by_cases h66 : i < 1899
            · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 1899; omega)
            · 
              by_cases h67 : i < 1904
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 1904; omega)
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 1908; omega)
        · 
          by_cases h68 : i < 1918
          · 
            by_cases h69 : i < 1912
            · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 1912; omega)
            · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 1918; omega)
          · 
            by_cases h70 : i < 1923
            · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 1923; omega)
            · 
              by_cases h71 : i < 1930
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 1930; omega)
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 1936; omega)
      · 
        by_cases h72 : i < 1971
        · 
          by_cases h73 : i < 1949
          · 
            by_cases h74 : i < 1942
            · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 1942; omega)
            · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 1949; omega)
          · 
            by_cases h75 : i < 1956
            · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 1956; omega)
            · 
              by_cases h76 : i < 1963
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 1963; omega)
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 1971; omega)
        · 
          by_cases h77 : i < 1991
          · 
            by_cases h78 : i < 1980
            · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 1980; omega)
            · 
              by_cases h79 : i < 1987
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 1987; omega)
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 1991; omega)
          · 
            by_cases h80 : i < 1995
            · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 1995; omega)
            · 
              by_cases h81 : i < 1999
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 1999; omega)
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 2000; omega)

end NarP03

end XYXAvoid
