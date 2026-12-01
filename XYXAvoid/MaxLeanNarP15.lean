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
# Shared Narayana Library Verification Part 15 (states 7500..7999)
-/

@[expose] public section

namespace XYXAvoid

section NarP15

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2953 0 2 1 0 [0,1,3,4,7,6])) (DN (SW 2955 0 2 1 0 [0,1,3,4,7,6]))) (BP 2 (DN (SW 7602 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 7606 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 8) (SB (SW 1761 0 1 0 0 [0,3,1,2,4,7,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 146 0 0 0 0 [0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 8) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1923 0 1 0 0 [0,3,1,2,4,5,7,6])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3)) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 1195 2 0 0 0 [5,5,4,0,2,1])) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1195 2 1 0 0 [1,1,0,2,3,4])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 2 0 0 [1,3,6,8])) (DG 8 0)) (BP 2 (DN (SW 7603 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (BS 2 (DG 7 1) (BP 2 (DN (SW 7611 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)))) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (SB (SW 1680 0 1 0 0 [5,0,3,1,2,6,4])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 44 0 0 0 0 [5,1])) (DR 6)) (DG 2 0)) (DG 1 0)) (DL 5)))) (DF 5) (DF 8) (DF 3)) (SB (SW 1661 2 0 0 0 [4,6,7,0,3,2,1])) (SB (SW 65 2 0 0 0 [6,7])) (DF 4) (DF 4) (SB (SW 1662 2 0 0 0 [4,6,7,0,3,2,1])) (DF 4) (SB (SW 137 0 0 0 0 [0,2,1])) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 176 2 0 0 0 [1,4,6])) (DF 0) (DF 1) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 7500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2954 0 2 1 0 [0,1,3,4,7,6])) (DG 3 1)) (BP 2 (DN (SW 5377 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1923 0 1 0 0 [0,3,1,2,4,5,7,6])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 147 0 0 0 0 [0,1,3])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 1240 0 2 0 0 [4,0,2,1,3,5])) (DF 4) (DF 6) (DF 4)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1240 1 2 0 0 [0,2,3,4,5,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7608 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 6 1)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 1682 0 1 0 0 [6,0,1,2,7,3,5])) (DF 8) (DF 8) (DF 8)) (DF 5) (DF 5) (DF 3) (DF 3) (SB (SW 1681 0 2 0 0 [3,0,2,1,4,5,6])) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1681 1 2 0 0 [0,1,2,3,5,4,6])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 680 0 2 0 0 [0,1,6,8])) (DG 8 0)) (BP 2 (DN (SW 7609 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 8) (SB (SW 1682 0 1 0 0 [6,0,1,2,7,3,5])) (DF 6) (DF 6) (SB (SW 1682 0 1 0 0 [6,0,1,2,7,3,5])) (DF 8) (DF 8) (DF 6)) (DF 5) (DF 5) (DF 3) (DF 3) (SB (SW 1242 0 2 0 0 [3,0,1,4,5,6])) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 1242 1 2 0 0 [0,1,3,5,4,6])) (DF 0) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 7502 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 1 0 0 [1,2,5,6])) (DG 7 1)) (BP 2 (DN (SW 789 0 1 0 0 [1,2,5,6])) (DG 7 1))) (DG 6 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2153 0 2 1 0 [0,1,3,7])) (DN (SW 2952 0 1 2 0 [0,1,2,3,4,6]))) (BP 2 (DN (SW 7612 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5382 0 1 2 0 [0,1,2,3,4,6,7,8])))) (DG 6 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 7) (SB (SW 1662 1 0 0 0 [4,7,6,0,2,3,1])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 7 0) (DG 6 0)) (BP 1 (DN (SW 66 1 0 0 0 [6,7])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 7) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 789 0 1 0 0 [1,2,5,6])) (DG 6 0)) (BP 1 (DN (SW 1924 0 1 0 0 [0,3,1,2,4,5,7,6])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3)) (DF 4) (SB (SW 1195 2 0 0 0 [5,5,4,0,2,1])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 44 0 0 0 0 [4,1])) (DR 5))) (DG 1 0)) (DL 4))) (DF 5) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DN (SW 44 0 0 0 0 [4,1])) (DG 1 0)) (DL 4)))) (DF 3))) (DF 4) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 176 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 7505 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 1 0 0 [1,2,5,6])) (DG 3 1)) (BP 2 (DN (SW 789 0 1 0 0 [1,2,5,6])) (DG 3 1))) (DG 6 0)) (BP 1 (BS 2 (BP 2 (DN (SW 4059 0 1 2 0 [0,1,2,3,4,6,7])) (DG 3 1)) (BP 2 (DN (SW 7613 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 6 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 789 0 1 0 0 [1,2,5,6])) (DG 6 0)) (BP 1 (DN (SW 1924 0 1 0 0 [0,3,1,2,4,5,7,6])) (DG 6 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 147 0 0 0 0 [0,1,3])) (DG 6 0)) (BP 1 (DG 7 0) (DG 6 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 4) (SB (SW 1240 0 2 0 0 [4,0,2,1,3,5])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 5) (BP 2 (DN (SW 44 0 0 0 0 [4,1])) (DG 3 1))) (DG 1 0)) (DL 4))) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 44 0 0 0 0 [4,1])) (DG 1 0)) (DL 4)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 4) (DF 6) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 176 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 7506 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 789 0 1 0 0 [1,2,4,5])) (DG 7 0)) (DG 6 1)) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7615 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 6 1)) (DG 5 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (SB (SW 1681 0 2 0 0 [3,0,2,1,4,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 44 0 0 0 0 [3,1])) (DG 5 0)) (DG 4 1)) (DG 1 0)) (DL 3)))) (DF 3) (DF 5) (DF 2)) (DF 8) (DF 8) (DF 8) (DF 7) (SB (SW 1757 0 1 0 0 [0,6,1,2,3,7,5])) (DF 7) (DF 8) (DF 8)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 2 1 0 0 [8,7,5])) (DG 7 0)) (BP 2 (DN (SW 789 0 1 0 0 [1,2,4,5])) (DG 7 0))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [5,7])) (DG 8 0)) (BP 2 (DN (SW 7616 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 7) (SB (SW 1757 0 1 0 0 [0,6,1,2,3,7,5])) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 44 0 0 0 0 [6,1])) (DG 5 0))) (DG 1 0)) (DL 6)))) (DF 7) (DF 8) (DF 6)) (DF 3) (SB (SW 1242 0 2 0 0 [3,0,1,4,5,6])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (BP 2 (DN (SW 44 0 0 0 0 [3,1])) (DG 5 0))) (DG 1 0)) (DL 3))) (DF 5) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 6) (DF 4))) (DF 3) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 7507 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7624 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7625 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7642 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7595 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 5400 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4066 0 1 2 0 [0,1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4055 1 0 2 0 [3,4,5,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1265 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,4,6,6,1])) (SB (SW 1919 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 782 2 0 0 0 [7,6,2,1])) (SB (SW 886 0 2 0 0 [3,1,2,4,7])) (DF 1) (DF 1) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,6,7])) (DF 5) (SB (SW 999 0 2 0 0 [3,3,1,2,4])) (DF 1)) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1910 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 7509 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7625 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7595 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5400 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4066 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4055 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3358 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1511 1 0 0 0 [7,5,4,6,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (BP 1 (DN (SW 1917 0 1 0 0 [6,6,2,1,3,7,4,5])) (DG 5 0))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 8) (SB (SW 887 0 2 0 0 [3,1,2,4,7])) (DF 1) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,6,7])) (DF 5) (SB (SW 1000 0 2 0 0 [3,3,1,2,4])) (DF 1)) (DF 2) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1911 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 7510 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7642 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7643 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4066 0 1 2 0 [0,1,2,4,5,7,8])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4066 1 0 2 0 [3,4,5,1,2,8,7])))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (SB (SW 1054 0 1 0 0 [6,2,1,7,5])) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1730 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1730 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 7511 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7643 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4066 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4066 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3375 0 1 2 0 [1,2,4,5,7,8])))) (BS 2 (DG 2 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (SB (SW 1596 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1596 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 7512 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4080 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 5404 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5404 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7632 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4086 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1765 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1777 0 1 0 0 [0,6,2,1,7,4,5])) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1765 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1777 0 2 0 0 [0,3,1,2,4,6,7])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 3))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1092 1 2 0 0 [0,3,4,1,6])) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 7513 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7644 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4793 1 0 2 0 [3,4,5,0,1,2,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4793 2 0 1 0 [6,7,8,0,2,1,5,4])) (DN (SW 4088 0 1 2 0 [0,1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1724 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 1753 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 5) (SB (SW 1753 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 1561 1 2 0 0 [0,3,4,1,7,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6645 2 0 1 0 [6,7,8,0,2,1,3,5,4])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4797 2 0 1 0 [6,7,8,0,2,1,5,4])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 5) (SB (SW 1375 0 2 0 0 [3,3,1,2,4,6])) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 7514 sl10 = true := rfl

private def st_7516 : NState := [(NF [0] [] [] [] 5 7),(NF [0,1,0] [[],[]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [1] [] [] [] 5 7),(NF [1,0,1] [[],[]] [] [] 7 7),(NF [1,2,1] [[0],[]] [] [] 7 7),(NF [2] [] [0] [] 5 7),(NF [2,0,2] [[],[0]] [] [] 1 7),(NF [2,1,2] [[],[0]] [] [] 1 7)]
private def t2 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5385 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 5388 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DN (SW 7618 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7621 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7593 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7594 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7593 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7594 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7642 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7595 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 5400 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4055 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5400 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4055 1 0 2 0 [3,4,5,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8]))))))))) (SB (SW 766 0 1 0 0 [6,2,7,4])) (SB (SW 1264 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (SB (SW 1774 0 1 0 0 [6,6,2,1,7,7,4])) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1090 0 1 0 0 [6,2,1,7,4])))))))) (SB (SW 1920 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2))
private theorem t2_ok : checkNarTree certNarTbl st_7516 3 t2 = true := rfl
private def t1 : NarTree := FR 1 t2 (SB (SW 1205 0 2 0 0 [3,1,2,4,6,7])) (SB (SW 1328 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (DF 5) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (SB (SW 1358 0 2 0 0 [3,1,2,4,4,6])) (DF 3)
private theorem t1_ok : checkNarTree certNarTbl st_7516 1 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 0 t1 (SB (SW 1205 1 2 0 0 [0,3,4,1,7,6])) (SB (SW 1328 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 2) (SB (SW 1267 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (SB (SW 1358 1 2 0 0 [0,3,4,1,1,7])) (DF 0)
private theorem t0_ok : checkNarTree certNarTbl st_7516 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_7516_ok : ∃ st tr, certNarTbl.get 7516 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7516) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def st_7517 : NState := [(NF [0] [] [] [] 5 7),(NF [0,1,0] [[],[]] [] [] 7 7),(NF [0,2,0] [[0],[0]] [] [] 7 7),(NF [1] [] [] [] 5 7),(NF [1,0,1] [[],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [2] [] [0] [] 5 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,1,2] [[0],[0]] [] [] 1 7)]
private def t5 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5388 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7621 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7594 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7594 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7595 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5400 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4055 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5400 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 5 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4055 1 0 2 0 [3,4,5,1,2,8,7])) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3374 0 1 2 0 [1,2,4,5,7,8])) (DN (SW 3358 0 1 2 0 [1,2,4,5,7,8]))))))))) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1090 0 1 0 0 [6,2,1,7,4])))))))) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (DG 1 0)) (DG 2 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1920 0 1 0 0 [6,6,2,1,7,7,4,5])) (DN (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (BP 1 (DN (SW 1917 0 1 0 0 [6,6,2,1,3,7,4,5])) (DG 5 0)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1917 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (DG 2 0))))) (DF 2))
private theorem t5_ok : checkNarTree certNarTbl st_7517 3 t5 = true := rfl
private def t4 : NarTree := FR 1 t5 (DF 8) (SB (SW 1329 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (DF 5) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 5) (SB (SW 988 0 2 0 0 [3,1,2,4,6])) (DF 3)
private theorem t4_ok : checkNarTree certNarTbl st_7517 1 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private def t3 : NarTree := FR 0 t4 (DF 7) (SB (SW 1329 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 2) (SB (SW 1700 1 2 0 0 [0,3,4,1,1,7,6])) (DF 2) (SB (SW 988 1 2 0 0 [0,3,4,1,7])) (DF 0)
private theorem t3_ok : checkNarTree certNarTbl st_7517 0 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private theorem st_7517_ok : ∃ st tr, certNarTbl.get 7517 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7517) (tr := t3) rfl (checkNarRoot_of rfl t3_ok)

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5386 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DG 2 1) (DN (SW 7619 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5395 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5395 1 0 2 0 [3,4,5,0,1,2,8,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4081 0 1 2 0 [0,1,2,4,5,7,8]))))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (SB (SW 1774 0 1 0 0 [6,6,2,1,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 766 0 1 0 0 [6,2,7,4])) (DN (SW 426 0 1 0 0 [6,1,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 426 1 0 0 0 [7,4,2])) (DN (SW 392 0 1 0 0 [6,1,5]))) (DL 7))) (DL 6)))) (DF 2) (DF 2)) (DF 8) (DF 5) (DF 3) (DF 5) (DF 8) (DF 5) (DF 5) (DF 3)) (DF 7) (DF 2) (DF 0) (DF 2) (DF 7) (DF 2) (DF 2) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 7518 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5387 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7620 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5396 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5396 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4082 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)))) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (SB (SW 1920 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1922 0 1 0 0 [0,6,2,1,3,7,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1206 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (DF 3) (DF 5) (DF 8) (DF 5) (DF 5) (DF 3)) (SB (SW 1206 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (DF 0) (DF 2) (DF 7) (DF 2) (DF 2) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 7519 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7578 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7581 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5366 1 0 2 0 [3,4,5,0,1,2,8,7])) (DN (SW 5369 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4777 1 0 2 0 [3,4,5,0,1,2,8,7]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1167 0 2 0 0 [3,1,2,4,4,6])) (DR 4))) (DG 1 0)) (DL 3)))) (DF 1) (DF 5) (DF 1) (DF 3)) (DF 5) (SB (SW 1266 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 1921 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 460 2 1 0 0 [6,7,3])) (DF 1) (DF 0) (DF 1) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 7520 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7581 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5369 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 4777 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1919 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 1367 1 0 0 0 [7,7,5,6,1,2]))) (BP 1 (DG 1 1) (DN (SW 845 1 0 0 0 [3,7,4,6,2]))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 2 0))))) (DF 2)) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 3)) (DF 7) (DF 1) (DF 0) (DF 1) (SB (SW 954 1 2 0 0 [0,0,3,4,7])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7579 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5367 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 5 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1) (DF 3)) (DF 7) (DF 1) (DF 0) (DF 1) (DF 7) (DF 1) (DF 1) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 7521 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7580 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5368 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1168 0 2 0 0 [3,1,2,4,4,6])) (DG 2 1))) (DG 1 0)) (DL 3)))) (DF 1) (DF 5) (DF 1) (DF 3)) (DF 2) (SB (SW 1921 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 229 1 2 0 0 [0,3,4])) (DF 1) (DF 0) (DF 1) (DF 7) (DF 1) (DF 1) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 7523 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5391 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 5394 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DN (SW 7622 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5390 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5407 1 0 2 0 [3,4,5,0,1,2,8,7])) (DN (SW 5376 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 4064 0 1 2 0 [0,1,2,4,5,7,8])))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 426 0 1 0 0 [6,1,5])) (SB (SW 883 0 1 0 0 [6,2,1,7,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 833 0 1 0 0 [6,2,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 5) (SB (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2])) (DF 2)) (DF 1) (SB (SW 1358 0 2 0 0 [3,1,2,4,4,6])) (DF 1) (DF 1) (SB (SW 1762 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (SB (SW 1171 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 0) (DF 2) (SB (SW 1390 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 7524 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5393 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7623 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5375 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1775 1 0 0 0 [3,7,5,4,6,1,2])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1765 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (SB (SW 1172 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 0) (DF 2) (DF 7) (DF 1) (DF 1) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 7525 sl17 = true := rfl

private def st_7526 : NState := [(NF [0] [] [] [] 5 7),(NF [0,1,0] [[0],[]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [1] [] [0] [] 5 7),(NF [1,0,1] [[],[0]] [] [] 1 7),(NF [1,2,1] [[0],[0]] [] [] 1 7),(NF [2] [] [0] [] 5 7),(NF [2,0,2] [[],[0]] [] [] 1 7),(NF [2,1,2] [[0],[0]] [] [] 1 7)]
private def t8 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4078 0 1 2 0 [0,1,2,4,5,7,8])) (DG 5 1)) (BP 2 (DN (SW 7630 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5262 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 7630 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5262 2 0 1 0 [6,7,8,0,2,1,5,4]))) (BP 2 (DN (SW 7626 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7629 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7629 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 7635 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7644 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4793 1 0 2 0 [3,4,5,0,1,2,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4793 2 0 1 0 [6,7,8,0,2,1,5,4])) (DN (SW 4057 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 3376 1 0 2 0 [4,5,1,2,8,7])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7]))))))))) (DF 5) (SB (SW 1267 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1167 0 1 0 0 [6,2,1,7,7,4])) (DG 5 0))) (DG 2 0)) (DL 6)))) (DF 5) (SB (SW 1762 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2))
private theorem t8_ok : checkNarTree certNarTbl st_7526 3 t8 = true := rfl
private def t7 : NarTree := FR 1 t8 (DF 5) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1167 0 2 0 0 [3,1,2,4,4,6])) (DR 4))) (DG 1 0)) (DL 3))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DN (SW 82 0 0 0 0 [3,4,2])) (DG 1 0)) (DL 3)))) (DF 2))) (DF 5) (SB (SW 1762 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1)
private theorem t7_ok : checkNarTree certNarTbl st_7526 1 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private def t6 : NarTree := FR 0 t7 (SB (SW 1502 1 2 0 0 [0,3,4,1,7,6])) (SB (SW 1118 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (SB (SW 756 1 2 0 0 [0,3,4,1])) (DF 0)
private theorem t6_ok : checkNarTree certNarTbl st_7526 0 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private theorem st_7526_ok : ∃ st tr, certNarTbl.get 7526 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7526) (tr := t6) rfl (checkNarRoot_of rfl t6_ok)

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (BP 2 (DG 5 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 5262 2 0 1 0 [6,7,8,0,2,1,5,4])) (DG 2 1)) (BP 2 (DN (SW 7629 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7635 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4793 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4057 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 3376 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3419 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1)))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1762 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 1765 0 1 0 0 [6,6,2,1,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5]))))) (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1199 0 1 0 0 [6,6,2,1,7,5])))) (DG 2 0))))) (DF 2)) (DF 5) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 5) (DF 5) (SB (SW 1763 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1)) (DF 7) (SB (SW 1117 2 1 0 0 [1,6,0,4,3])) (DF 0) (DF 1) (SB (SW 1515 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (SB (SW 757 1 2 0 0 [0,1,7,6])) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 7527 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5398 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DG 2 1) (DN (SW 7627 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 6640 2 0 1 0 [6,7,8,0,2,1,3,5,4])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6645 2 0 1 0 [6,7,8,0,2,1,3,5,4])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4797 2 0 1 0 [6,7,8,0,2,1,5,4]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1167 0 1 0 0 [6,2,1,7,7,4])) (DG 5 0))) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 5) (DF 8) (DF 1) (DF 1) (DF 5) (DF 5) (SB (SW 1764 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1)) (DF 7) (DF 2) (DF 0) (DF 1) (DF 7) (DF 1) (DF 2) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 7528 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4079 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7634 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5261 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 5399 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7628 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7633 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4083 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 4087 0 2 1 0 [0,2,1,7,8,4,5])) (DG 2 1)))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (SB (SW 1762 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1776 0 1 0 0 [0,6,2,1,7,4,5])) (DG 5 0)) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 8) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1168 0 2 0 0 [3,1,2,4,4,6])) (DG 2 1))) (DG 1 0)) (DL 3))) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 82 0 0 0 0 [3,4,2])) (DG 1 0)) (DL 3)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 5) (SB (SW 1765 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1)) (SB (SW 1493 2 1 0 0 [1,6,7,0,4,3])) (DF 2) (DF 0) (DF 1) (DF 7) (DF 1) (DF 2) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 7529 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2157 0 2 1 0 [0,2,1,8])) (DG 2 1)) (BP 2 (DN (SW 1964 2 0 1 0 [7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 1972 0 2 1 0 [0,2,1])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4061 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 5397 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 4065 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (SB (SW 1917 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1773 0 1 0 0 [6,6,2,1,7,4,5])) (DG 5 0))) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 5) (SB (SW 575 0 2 0 0 [3,1,2,4])) (DF 1) (DF 1) (SB (SW 1012 0 2 0 0 [3,3,2,4,6])) (DF 5) (SB (SW 1758 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 2) (DF 2) (DF 0) (DF 1) (SB (SW 1199 1 2 0 0 [0,0,3,4,1,6])) (DF 1) (DF 2) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 7530 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7635 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4057 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 3376 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3421 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1765 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1)))) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1199 0 1 0 0 [6,6,2,1,7,5])) (DG 5 0))) (DG 2 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1)))) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1199 0 2 0 0 [3,3,1,2,4,7])) (DR 4))) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 4) (SB (SW 1104 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (SB (SW 1120 1 2 0 0 [0,3,4,1,6])) (DF 1) (SB (SW 772 1 2 0 0 [0,3,4,1])) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 7531 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 6640 2 0 1 0 [6,7,8,0,2,1,3,5,4])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4797 2 0 1 0 [6,7,8,0,2,1,5,4])))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DN (SW 1763 0 2 0 0 [3,3,1,2,4,6,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 1459 2 0 0 0 [4,7,6,3,2,1]))))) (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 2) (DF 0) (DF 1) (DF 7) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 5261 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7633 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4087 0 2 1 0 [0,2,1,7,8,4,5])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 2 0) (DG 5 0))))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1764 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1782 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1)))) (BP 0 (BS 2 (DL 4) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 1763 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 2) (DF 0) (DF 1) (DF 7) (DF 1) (DF 2) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 7532 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7631 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4056 0 1 2 0 [0,1,2,4,5,7,8]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 4) (DF 1) (DF 0) (DF 1) (DF 4) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4080 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 5404 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5404 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7632 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4086 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1765 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1777 0 1 0 0 [0,6,2,1,7,4,5])) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1765 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1777 0 2 0 0 [0,3,1,2,4,6,7])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 3))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1092 1 2 0 0 [0,3,4,1,6])) (DF 1) (DF 0) (DF 1) (DF 4) (DF 1) (DF 1) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 7534 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7582 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7585 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 1465 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7585 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,1,7,5]))) (DG 1 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)))))) (DF 2)) (SB (SW 954 0 2 0 0 [3,3,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 954 1 2 0 0 [0,0,3,4,7])) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7583 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 7) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 7536 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7584 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 7) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7586 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5365 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 1390 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1336 1 2 0 0 [0,0,3,4,1,7])) (DR 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 2) (SB (SW 722 0 1 0 0 [6,2,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,1,7,5])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1766 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7587 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 7) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1337 1 2 0 0 [0,0,3,4,1,7])) (DR 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 2 0 0 [1,2,6,7])) (DF 1) (DF 1) (DF 1))
]
private theorem sl26_ok : checkNarSlice certNarTbl 7539 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7588 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7591 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7591 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 5374 0 1 2 0 [0,1,2,3,4,5,7,8]))))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3392 1 0 2 0 [4,5,1,2,8,7]))))))))) (DF 2) (SB (SW 1769 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1766 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1766 0 2 0 0 [0,3,1,2,4,6,7])) (DF 1)) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 0) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,7])) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 7542 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7591 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5374 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 3392 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 1753 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 472 0 1 0 0 [2,1,5]))))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 774 1 0 0 0 [7,5,4,1])))))))) (DF 2)) (DF 1) (SB (SW 954 0 2 0 0 [3,3,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 373 0 2 0 0 [3,2,7])) (DF 1)) (SB (SW 1515 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 0) (DF 2) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7589 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5371 0 2 1 0 [0,2,1,7,8,3,4,5]))))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 7) (DF 1) (DF 0) (DF 2) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 7543 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7590 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5373 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1)))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 7) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 740 1 2 0 0 [0,1,7,6])) (DR 1))) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 0)) (DF 2) (SB (SW 1766 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 2 0 0 [1,2,6,7])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7592 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 7545 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5405 0 1 2 0 [0,1,2,4,5,6,7,8])) (DN (SW 4070 0 1 2 0 [0,1,2,4,5,7,8]))) (BP 2 (DN (SW 7636 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4068 0 1 2 0 [0,1,2,4,5,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (SB (SW 392 0 1 0 0 [6,1,5])) (SB (SW 688 0 1 0 0 [6,2,1,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1074 0 1 0 0 [6,2,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1759 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1759 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5406 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 7637 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1571 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 0) (DF 1) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 7547 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5417 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1)) (BP 2 (DN (SW 7640 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5260 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 7640 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5260 2 0 1 0 [6,7,8,0,2,1,5,4]))) (BP 2 (DN (SW 7638 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5412 0 1 2 0 [0,1,2,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5412 0 2 1 0 [0,2,1,7,8,3,4,5])) (DN (SW 4076 0 1 2 0 [0,1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 2601 1 0 2 0 [4,5,1,2,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (SB (SW 1390 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1336 0 1 0 0 [6,6,2,1,7,4])) (DG 5 0))) (DG 2 0)) (DL 6)))) (DF 2) (SB (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 5) (SB (SW 1390 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1336 0 2 0 0 [3,3,1,2,4,6])) (DR 4))) (DG 1 0)) (DL 3))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 91 0 0 0 0 [3,4,2])) (DG 1 0)) (DL 3)))) (DF 2))) (DF 1) (SB (SW 1759 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (SB (SW 756 1 2 0 0 [0,3,4,1])) (DF 0) (DF 1) (SB (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 1) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 7549 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 5044 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 4 1))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 5047 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (SB (SW 188 2 0 0 0 [3,3,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2846 0 2 1 0 [0,1,3,8,4,5])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 2334 0 2 1 0 [0,1,3,2,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (SB (SW 1048 2 0 0 0 [5,7,6,2,1])) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2846 0 1 2 0 [0,1,2,5,6,7])) (DN (SW 2845 0 1 2 0 [0,1,2,5,6,7]))) (DL 6))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 1629 1 0 0 0 [7,3,5,4,0,6,1])) (DF 6) (DF 7) (DF 7) (SB (SW 884 0 1 0 0 [6,1,2,7,5])) (DF 6) (DF 6) (DF 7)) (SB (SW 38 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 5) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (SB (SW 44 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3])))
]
private theorem sl32_ok : checkNarSlice certNarTbl 7550 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 2847 0 1 2 0 [0,1,2,5,6,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 1629 1 0 0 0 [7,3,5,4,0,6,1])) (DF 8) (DF 6) (DF 6) (DF 8) (DF 8) (DF 8) (DF 6)) (SB (SW 38 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 5) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 0) (SB (SW 44 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2330 2 0 1 0 [6,7,1,2,5]))) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (SB (SW 1048 1 0 0 0 [7,5,4,3,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 2330 2 0 1 0 [6,7,1,2,5]))) (DL 6)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 907 0 1 0 0 [6,2,7,4,5])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2846 0 1 2 0 [0,1,2,5,6,7])) (DN (SW 2845 0 1 2 0 [0,1,2,5,6,7]))) (DL 6)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (SB (SW 1142 0 1 0 0 [6,0,1,2,3,5])) (DF 6) (DF 7) (DF 7) (SB (SW 907 0 1 0 0 [6,2,7,4,5])) (DF 6) (DF 6) (DF 7)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl33_ok : checkNarSlice certNarTbl 7554 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 451 0 2 0 0 [1,3,8])) (DN (SW 621 0 2 0 0 [0,1,3,7]))) (DG 3 0))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 82 0 0 0 0 [7,0,1])) (DF 3) (DF 3) (DF 6) (DF 8) (DF 3) (DF 3) (DF 3)) (SB (SW 582 2 0 0 0 [5,6,0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 71 0 0 0 0 [7,0,3]))))) (DL 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1017 1 2 0 0 [0,2,1,6,5]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 198 0 0 0 0 [0,4,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 71 0 0 0 0 [4,0,2]))) (DG 3 0))) (DL 0))))) (SB (SW 198 1 0 0 0 [2,0,0,3])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 1005 1 0 0 0 [4,7,5,0,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1767 1 0 0 0 [4,7,6,5,0,2,1])))
]
private theorem sl34_ok : checkNarSlice certNarTbl 7558 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 198 0 0 0 0 [0,7,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 71 0 0 0 0 [7,0,3]))) (DG 2 0))) (DL 0))))) (SB (SW 198 1 0 0 0 [2,0,0,3])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (SB (SW 198 0 0 0 0 [0,4,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1130 0 2 0 0 [4,1,2,3,5]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DG 7 0) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))))) (DG 2 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (DL 4) (BP 2 (DG 5 0) (DN (SW 71 0 0 0 0 [3,0,2]))))) (DL 0))))) (DF 7) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 4) (BP 2 (DG 5 0) (DN (SW 71 1 0 0 0 [0,1,2]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DL 6) (BP 2 (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5])) (DR 6)))) (DG 2 0))) (DL 0))) (DF 6) (SB (SW 794 0 1 0 0 [6,0,2,7,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 7) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7))
]
private theorem sl35_ok : checkNarSlice certNarTbl 7561 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 1413 0 1 0 0 [0,1,2,3,4,5]))) (DG 6 1))) (DG 2 0))) (DL 0))) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 0) (DN (SW 70 1 0 0 0 [0,1,2]))) (DG 5 1))) (DL 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 0) (DN (SW 71 1 0 0 0 [0,1,2]))) (DG 5 1))) (DL 0))))) (SB (SW 198 0 0 0 0 [0,3,3,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DG 4 0) (DN (SW 71 0 0 0 0 [3,0,2]))) (DG 4 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)))) (SB (SW 1767 0 1 0 0 [0,6,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 1767 0 1 0 0 [0,6,1,2,3,4,5])))
]
private theorem sl36_ok : checkNarSlice certNarTbl 7564 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DR 3) (DN (SW 1019 2 0 0 0 [4,3,5,0,2]))) (DL 3))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 2 (BP 2 (DR 3) (DN (SW 180 2 0 0 0 [3,4,3,6]))) (DL 3))) (DL 0))))) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1019 1 2 0 0 [1,0,3,4,5]))) (DG 3 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 180 1 0 0 0 [0,1,0,2]))) (DG 3 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 1005 0 1 0 0 [0,6,2,3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 2 1) (DN (SW 180 0 0 0 0 [6,0,6,1]))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 6) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 2845 1 2 0 0 [3,4,5,8,0,1]))) (DL 6))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 767 1 2 0 0 [0,4,1,6])) (DF 0) (SB (SW 44 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))) (SB (SW 38 0 0 0 0 [0,2])) (DF 6) (DF 2) (DF 2) (DF 8) (DF 6) (DF 6) (DF 2)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 4) (DF 3) (DF 3) (DF 1))
]
private theorem sl37_ok : checkNarSlice certNarTbl 7565 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,4,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 32 0 0 0 0 [0,1])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1352 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 61 2 0 0 0 [7,6])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1352 0 2 0 0 [3,1,2,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1352 0 2 0 0 [3,1,2,4,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl38_ok : checkNarSlice certNarTbl 7567 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 3417 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1352 0 2 0 0 [3,1,2,4,5,6])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 451 2 1 0 0 [8,7,5])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2839 0 2 1 0 [0,2,1,8,7,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 582 1 2 0 0 [0,5,1,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 69 0 0 0 0 [3,0,1])) (DF 1) (DF 6) (DF 1) (DF 5) (DF 1) (DF 1) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 3808 0 1 2 0 [0,1,2,3,4,6,8]))) (DL 5))) (DL 1))) (DL 0))) (SB (SW 1923 1 2 0 0 [0,1,2,3,4,6,5,7])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (SB (SW 147 1 0 0 0 [0,2,1]))) (SB (SW 72 1 0 0 0 [6,4,3])) (DF 5) (DF 8) (DF 6) (DF 8) (DF 5) (DF 5) (SB (SW 44 1 0 0 0 [6,3]))) (SB (SW 72 2 0 0 0 [2,5,6])) (DF 1) (DF 3) (DF 2) (DF 3) (DF 1) (DF 1) (SB (SW 44 2 0 0 0 [2,6])))
]
private theorem sl39_ok : checkNarSlice certNarTbl 7570 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DG 8 0) (DN (SW 5030 0 1 2 0 [0,1,2,3,4,5,6,8]))))) (DL 1))) (DL 0))) (SB (SW 1924 1 2 0 0 [0,1,2,3,4,6,5,7])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 6) (DF 8) (DF 4) (DF 4) (DF 6) (DF 5) (DF 8) (DF 4)) (SB (SW 59 2 0 0 0 [5,6])) (DF 1) (DF 3) (DF 2) (DF 3) (DF 1) (DF 1) (SB (SW 50 2 0 0 0 [2,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2332 0 2 1 0 [0,2,1,3,4])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DR 3))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 140 0 0 0 0 [3,0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7082 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 5042 2 0 1 0 [5,8,6,7,0,2,3,4]))) (DL 5)))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0) (DF 0) (DF 0)) (SB (SW 1218 0 1 0 0 [5,0,1,6,3,4])) (DF 5) (DF 6) (DF 7) (DF 8) (DF 5) (DF 5) (DF 6)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl40_ok : checkNarSlice certNarTbl 7573 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 1979 1 0 2 0 [5,4,6]))) (DG 3 0)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 7) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7138 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7141 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7161 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 1265 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 6) (SB (SW 1919 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,6,7])) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (SB (SW 1167 1 2 0 0 [0,3,4,1,1,7])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7141 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 69 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 8) (DF 3) (DF 1) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,6,7])) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2))
]
private theorem sl41_ok : checkNarSlice certNarTbl 7577 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7139 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7162 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 1) (DF 1) (DF 8) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (SB (SW 1168 1 2 0 0 [0,3,4,1,1,7])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7140 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7124 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 1919 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 38 0 0 0 0 [0,1])) (DF 3) (DF 1) (DF 1) (DF 8) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7161 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 6) (SB (SW 1054 0 1 0 0 [6,2,1,7,5])) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1))
]
private theorem sl42_ok : checkNarSlice certNarTbl 7580 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 1862 0 1 0 0 [6,6,2,1,7,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (DL 3)) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7162 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7163 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 1054 0 1 0 0 [6,2,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7116 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 5062 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (SB (SW 589 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 992 0 1 0 0 [6,2,7,7,4])) (DF 2)) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (SB (SW 1336 1 2 0 0 [0,0,3,4,1,7])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2))
]
private theorem sl43_ok : checkNarSlice certNarTbl 7583 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7117 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (SB (SW 1337 1 2 0 0 [0,0,3,4,1,7])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7165 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7168 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7168 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 7169 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1724 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 5) (SB (SW 1753 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 1724 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 3) (SB (SW 1753 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7168 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7169 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 178 1 0 0 0 [3,7,5])))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (SB (SW 1725 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 3) (SB (SW 471 0 2 0 0 [1,2,7])) (DF 1)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl44_ok : checkNarSlice certNarTbl 7587 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7166 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5115 0 2 1 0 [0,2,1,6,7,8,4,5])))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 3) (SB (SW 1375 0 2 0 0 [3,3,1,2,4,6])) (DF 1)) (DF 1) (DF 0) (SB (SW 740 1 2 0 0 [0,1,7,6])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7167 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5117 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1753 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 3) (SB (SW 472 0 2 0 0 [1,2,7])) (DF 1)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7169 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl45_ok : checkNarSlice certNarTbl 7590 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5086 1 0 2 0 [3,4,5,0,1,2,8,7])) (DN (SW 5089 1 0 2 0 [3,4,5,0,1,2,8,7]))) (BP 2 (DN (SW 7136 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 5085 1 0 2 0 [3,4,5,0,1,2,8,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5101 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 5104 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 426 1 0 0 0 [7,4,2])) (SB (SW 883 1 0 0 0 [7,5,4,6,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 833 1 0 0 0 [7,5,4,6,1])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (SB (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2)) (SB (SW 1171 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 5) (SB (SW 1390 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1762 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl46_ok : checkNarSlice certNarTbl 7593 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5088 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1)) (BP 2 (DN (SW 7137 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5103 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1775 0 1 0 0 [6,6,2,1,7,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1172 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 5) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1765 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5100 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 7158 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1571 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 7594 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (BS 2 (BP 2 (DN (SW 3818 0 2 1 0 [0,1,3,2,8,7,6])) (DN (SW 2334 0 1 2 0 [0,1,2,3,6]))) (DL 8))) (DL 4))) (DL 0))) (SB (SW 144 0 0 0 0 [0,3,1])) (DF 8) (SB (SW 145 0 0 0 0 [0,1,3])) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (SB (SW 1923 0 1 0 0 [0,3,1,2,4,5,7,6])) (DF 8) (DF 8) (SB (SW 146 0 0 0 0 [0,1,3]))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (DF 6) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 2334 0 1 2 0 [0,1,2,3,6]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (SB (SW 144 0 0 0 0 [0,3,1])) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 44 1 0 0 0 [7,6]))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (DF 6) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4])))
]
private theorem sl48_ok : checkNarSlice certNarTbl 7596 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DN (SW 2846 0 2 1 0 [0,1,3,8,4,5]))) (DG 6 0)) (BS 2 (BP 2 (DG 8 0) (DN (SW 2334 0 2 1 0 [0,1,3,2,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (SB (SW 72 0 0 0 0 [7,3,1])) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 44 0 0 0 0 [7,1]))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (SB (SW 44 0 0 0 0 [4,1])) (SB (SW 167 0 0 0 0 [4,2,1])) (SB (SW 892 0 2 0 0 [4,1,3,5,7])) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 2 0 0 0 [1,5,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 2 0 0 0 [1,6]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 2334 0 1 2 0 [0,1,2,3,5]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (SB (SW 72 0 0 0 0 [7,3,1])) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 44 0 0 0 0 [7,1]))) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 4) (SB (SW 44 2 0 0 0 [4,6]))) (SB (SW 72 2 0 0 0 [1,5,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3])))
]
private theorem sl49_ok : checkNarSlice certNarTbl 7598 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2846 0 2 1 0 [0,1,3,8,4,5])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 2334 0 2 1 0 [0,1,3,2,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (DL 4))) (DL 0))) (DF 8) (DF 8) (SB (SW 44 0 0 0 0 [7,1])) (DF 3) (DF 8) (DF 3) (DF 8) (SB (SW 44 0 0 0 0 [7,1]))) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (DF 6) (DF 6) (SB (SW 884 2 0 0 0 [5,7,6,4,1])) (DF 4) (DF 4) (DF 6)) (SB (SW 58 2 0 0 0 [5,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (BS 2 (BP 2 (DN (SW 3819 0 2 1 0 [0,1,3,2,8,7,6])) (DG 3 1)) (DL 8))) (DL 4))) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (DN (SW 1343 0 1 0 0 [0,1,3,2,6,7]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (DF 6) (DF 6) (DF 6) (DF 4) (DF 4) (DF 7)) (SB (SW 72 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl50_ok : checkNarSlice certNarTbl 7600 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 3820 0 1 2 0 [0,1,2,3,6,7,8])) (DN (SW 2844 0 1 2 0 [0,1,2,3,6,8]))))) (DL 4))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (SB (SW 1923 0 1 0 0 [0,3,1,2,4,5,7,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 8) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (DN (SW 1343 0 1 0 0 [0,1,3,2,6,7]))) (DL 4))) (DL 0)))) (DF 3)) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (DF 6) (DF 6) (DF 6) (DF 4) (DF 4) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 5041 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 3821 0 1 2 0 [0,1,2,3,5,7,8]))))) (DL 4))) (DL 0))) (SB (SW 59 2 0 0 0 [6,7])) (DF 4) (SB (SW 65 2 0 0 0 [7,6])) (DF 7) (SB (SW 1924 0 2 0 0 [0,2,1,3,4,5,6,7])) (DF 4) (DF 4) (SB (SW 66 2 0 0 0 [7,6]))) (DF 8) (DF 8) (DF 3) (DF 3) (DF 8) (DF 5) (DF 8) (DF 3)) (SB (SW 59 2 0 0 0 [4,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 2 0 0 0 [1,6])))
]
private theorem sl51_ok : checkNarSlice certNarTbl 7602 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 2548 0 1 2 0 [1,2,3,5,8]))))) (BP 1 (DG 5 0) (DG 5 0)))) (DL 0))) (DF 8) (DF 8) (DF 3) (DF 3) (DF 8) (DF 6) (DF 8) (DF 3)) (SB (SW 59 2 0 0 0 [6,7])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 44 0 0 0 0 [4,1]))) (SB (SW 72 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2842 0 1 2 0 [0,1,2,3,5,6]))))) (DL 4))) (DL 0))) (DF 8) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4) (DF 4) (SB (SW 146 0 0 0 0 [0,1,2]))) (SB (SW 892 0 1 0 0 [6,1,2,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 7) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 2843 0 1 2 0 [0,1,2,3,6,8])) (DG 3 1)))) (DL 4))) (DL 0))) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 6 0) (DN (SW 1343 0 1 0 0 [0,1,3,2,6,7]))) (DL 4))) (DL 0)))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 72 0 0 0 0 [4,2,1])) (DF 4) (DF 6) (DF 6) (DF 6) (DF 4) (DF 4) (DF 7)) (SB (SW 72 1 0 0 0 [0,3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3))
]
private theorem sl52_ok : checkNarSlice certNarTbl 7604 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 2846 0 1 2 0 [0,1,2,5,6,7])) (DN (SW 2845 0 1 2 0 [0,1,2,5,6,7]))) (DL 6))) (DL 3))) (DL 0))) (SB (SW 1628 0 1 0 0 [6,0,1,2,7,3,5])) (DF 6) (SB (SW 44 0 0 0 0 [6,1])) (SB (SW 767 0 1 0 0 [6,2,7,4])) (SB (SW 892 0 1 0 0 [6,1,2,7,5])) (DF 6) (DF 6) (SB (SW 44 0 0 0 0 [6,1]))) (SB (SW 72 0 0 0 0 [3,2,1])) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3) (DF 3) (SB (SW 44 0 0 0 0 [3,1]))) (SB (SW 72 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 2847 0 1 2 0 [0,1,2,5,6,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 3))) (DL 0))) (SB (SW 1628 0 1 0 0 [6,0,1,2,7,3,5])) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 44 0 0 0 0 [6,1]))) (SB (SW 72 0 0 0 0 [3,2,1])) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3) (DF 3) (SB (SW 44 0 0 0 0 [3,1]))) (SB (SW 72 1 0 0 0 [0,2,3])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3])))
]
private theorem sl53_ok : checkNarSlice certNarTbl 7607 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (DG 6 1) (BP 2 (DG 8 0) (DN (SW 2848 0 1 2 0 [0,1,2,5,6,8]))))) (DL 3))) (DL 0))) (DF 8) (DF 8) (DF 6) (DF 6) (DF 8) (DF 8) (DF 8) (DF 6)) (SB (SW 59 2 0 0 0 [5,6])) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3) (DF 3) (SB (SW 44 0 0 0 0 [3,1]))) (SB (SW 59 2 0 0 0 [4,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 2847 0 1 2 0 [0,1,2,4,7,8]))) (DL 6))) (DL 3))) (DL 0))) (SB (SW 144 1 0 0 0 [3,5,4])) (DF 6) (DF 8) (DF 8) (DF 8) (DF 6) (DF 6) (SB (SW 44 0 0 0 0 [6,1]))) (SB (SW 144 0 0 0 0 [0,2,1])) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3) (DF 3) (SB (SW 44 2 0 0 0 [3,6]))) (SB (SW 144 2 0 0 0 [4,5,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 5042 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 2 1)) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 3 0) (BP 2 (DG 7 0) (DG 6 0)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 8) (DF 3) (DF 3) (DF 8) (DF 5) (DF 8) (DF 3)) (SB (SW 59 2 0 0 0 [4,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl54_ok : checkNarSlice certNarTbl 7609 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 6 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 5045 0 2 1 0 [0,1,3,2,8,4,7,6])) (DN (SW 5048 0 1 2 0 [0,1,2,3,4,6,7,8]))))))) (DL 0))) (DF 7) (SB (SW 1924 0 1 0 0 [0,3,1,2,4,5,7,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 7) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 6 0) (DG 7 0)))) (DL 0)))) (DF 3)) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 4) (DF 6) (DF 2)) (SB (SW 59 1 0 0 0 [3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 6 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5046 0 2 1 0 [0,1,3,2,8,4,7,6]))))))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 4) (DF 6) (DF 2)) (SB (SW 59 1 0 0 0 [3,4])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5046 0 2 1 0 [0,1,3,2,7,4,6,5]))))))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 4) (DF 5) (DF 2)) (DF 8) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,3])))
]
private theorem sl55_ok : checkNarSlice certNarTbl 7612 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 8 0) (DN (SW 2548 2 0 1 0 [8,6,7,1,5]))) (BP 2 (DG 8 0) (DG 8 0)))))) (DL 0))) (SB (SW 1588 0 1 0 0 [6,0,1,2,7,3,5])) (DF 8) (DF 8) (DF 7) (DF 8) (DF 7) (DF 8) (SB (SW 44 0 0 0 0 [6,1]))) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 3) (DF 5) (DF 2)) (SB (SW 59 1 0 0 0 [2,3])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 6 1) (BP 2 (DG 8 0) (DN (SW 3824 0 1 2 0 [0,1,2,3,5,6,8]))))))) (DL 0))) (DF 7) (DF 8) (DF 6) (DF 6) (DF 8) (DF 7) (DF 8) (DF 6)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 3) (DF 5) (DF 2)) (SB (SW 59 1 0 0 0 [2,3])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (SB (SW 50 1 0 0 0 [0,3]))),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 8 0) (DN (SW 5047 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 2 1)))) (DL 0))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 5 1) (BP 2 (DG 7 0) (DG 6 0)))) (DL 0)))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 59 2 0 0 0 [4,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4) (DF 8) (DF 4))
]
private theorem sl56_ok : checkNarSlice certNarTbl 7615 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5080 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 5083 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DN (SW 7132 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7135 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7122 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 7141 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7122 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7141 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7161 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DL 3))) (DL 0))) (SB (SW 766 0 1 0 0 [6,2,7,4])) (SB (SW 1264 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (SB (SW 1774 0 1 0 0 [0,6,2,1,3,7,4])) (DF 6) (SB (SW 1920 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2)) (SB (SW 1205 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (SB (SW 1373 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (DF 3) (SB (SW 1167 0 2 0 0 [3,1,2,4,4,6]))) (SB (SW 1205 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 1373 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (SB (SW 1267 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1167 1 2 0 0 [0,3,4,1,1,7])))
]
private theorem sl57_ok : checkNarSlice certNarTbl 7618 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5083 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7135 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7141 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7141 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DL 3))) (DL 0))) (DF 2) (SB (SW 69 0 0 0 0 [6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (DL 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1920 0 1 0 0 [6,6,2,1,7,7,4,5])) (DN (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DN (SW 1483 0 1 0 0 [6,2,1,7,4,5]))) (DL 3))) (DL 0)))) (DF 2)) (DF 8) (DF 3) (DF 5) (DF 5) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 3) (DF 3) (DF 5)) (DF 7) (DF 0) (DF 2) (DF 2) (SB (SW 1700 1 2 0 0 [0,3,4,1,1,7,6])) (DF 0) (DF 0) (DF 2))
]
private theorem sl58_ok : checkNarSlice certNarTbl 7619 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5081 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DG 2 1) (DN (SW 7133 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7139 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7139 1 0 2 0 [3,4,5,0,1,2,6,8,7])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7162 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DL 3))) (DL 0))) (SB (SW 1774 0 1 0 0 [0,6,2,1,3,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 8) (DF 3) (SB (SW 1374 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (DF 8) (DF 3) (DF 3) (SB (SW 1168 0 2 0 0 [3,1,2,4,4,6]))) (DF 7) (DF 0) (SB (SW 1374 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (DF 7) (DF 0) (DF 0) (SB (SW 1168 1 2 0 0 [0,3,4,1,1,7])))
]
private theorem sl59_ok : checkNarSlice certNarTbl 7620 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5082 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7134 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7123 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7123 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7124 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DL 3))) (DL 0))) (DF 2) (SB (SW 1920 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1922 0 1 0 0 [6,6,2,1,7,7,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1206 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (DF 5) (DF 5) (DF 8) (DF 3) (DF 3) (DF 5)) (SB (SW 1206 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 2) (DF 2) (DF 7) (DF 0) (DF 0) (DF 2))
]
private theorem sl60_ok : checkNarSlice certNarTbl 7621 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7112 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 5051 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7116 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DN (SW 5062 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (DL 3))) (DL 0))) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1167 0 2 0 0 [3,1,2,4,4,6])) (DR 4))) (DG 1 0)) (DL 0)))) (DF 1) (DF 3) (DF 1) (DF 5)) (DF 5) (SB (SW 1266 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 1921 0 1 0 0 [6,6,2,1,7,7,4,5])) (DF 2)) (SB (SW 39 1 0 0 0 [2,3])) (DF 0) (SB (SW 1362 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1336 1 2 0 0 [0,0,3,4,1,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7113 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7117 1 0 2 0 [3,4,5,0,1,2,6,8,7]))))) (DL 3))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1) (DF 5)) (DF 7) (DF 0) (SB (SW 1363 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 7) (DF 0) (DF 0) (SB (SW 1337 1 2 0 0 [0,0,3,4,1,7])))
]
private theorem sl61_ok : checkNarSlice certNarTbl 7622 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5086 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 5089 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DN (SW 7136 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5085 0 1 2 0 [0,1,2,3,4,5,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5101 1 0 2 0 [3,4,5,0,1,2,8,7])) (DN (SW 5104 1 0 2 0 [3,4,5,0,1,2,8,7])))) (DG 1 1)) (DL 3))) (DL 0))) (SB (SW 426 0 1 0 0 [6,1,5])) (SB (SW 883 0 1 0 0 [6,2,1,7,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 833 0 1 0 0 [6,2,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 5) (SB (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2])) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1762 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (SB (SW 1171 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (DF 2) (SB (SW 1390 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl62_ok : checkNarSlice certNarTbl 7624 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5088 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7137 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5103 1 0 2 0 [3,4,5,0,1,2,8,7])) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (SB (SW 1918 1 0 0 0 [7,7,5,4,0,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1775 1 0 0 0 [7,7,5,4,6,1,2])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (SB (SW 1172 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (DF 2) (DF 7) (DF 0) (DF 0) (DF 1))
]
private theorem sl63_ok : checkNarSlice certNarTbl 7625 sl63 = true := rfl

private def st_7626 : NState := [(NF [0] [] [] [] 6 7),(NF [0,1,0] [[0],[]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [1] [] [0] [] 6 7),(NF [1,0,1] [[],[0]] [] [] 1 7),(NF [1,2,1] [[0],[0]] [] [] 1 7),(NF [2] [] [0] [] 6 7),(NF [2,0,2] [[],[0]] [] [] 1 7),(NF [2,1,2] [[0],[0]] [] [] 1 7)]
private def t10 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3868 0 1 2 0 [0,1,2,4,5,7,8])) (DG 5 1)) (BP 2 (DN (SW 7147 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7148 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 7147 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7148 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (BP 2 (DN (SW 7142 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7145 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7145 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 7156 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7125 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7127 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7127 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 7169 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))) (DL 0))) (DF 5) (SB (SW 1267 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1167 0 1 0 0 [6,2,1,7,7,4])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 5) (SB (SW 1762 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 5) (SB (SW 1267 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1167 0 2 0 0 [3,1,2,4,4,6])) (DR 4))) (DG 1 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DN (SW 82 0 0 0 0 [3,4,2])) (DG 1 0)) (DL 0)))) (DF 2))) (DF 3) (SB (SW 1762 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1))
private theorem t10_ok : checkNarTree certNarTbl st_7626 1 t10 = true := rfl
private def t9 : NarTree := FR 0 t10 (SB (SW 1502 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 1413 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,7]))
private theorem t9_ok : checkNarTree certNarTbl st_7626 0 t9 = true := checkNarTree_freeze_fast_of rfl t10_ok rfl
private theorem st_7626_ok : ∃ st tr, certNarTbl.get 7626 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_7626) (tr := t9) rfl (checkNarRoot_of rfl t9_ok)

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (BP 2 (DG 5 1) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 7148 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 7145 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7156 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7168 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 7169 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1762 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 178 1 0 0 0 [3,7,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DN (SW 178 1 0 0 0 [3,7,5]))))) (DL 0)))) (DF 2)) (DF 5) (SB (SW 1700 0 2 0 0 [3,1,2,4,4,6,7])) (DF 1) (DF 1) (DF 5) (DF 3) (SB (SW 1763 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 7) (DF 0) (DF 2) (DF 1) (SB (SW 1515 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 2))
]
private theorem sl64_ok : checkNarSlice certNarTbl 7627 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 5092 0 1 2 0 [0,1,2,3,4,5,7,8]))) (BP 2 (DG 2 1) (DN (SW 7143 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5094 0 2 1 0 [0,2,1,6,7,8,4,5])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7166 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5115 0 2 1 0 [0,2,1,6,7,8,4,5]))))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1167 0 1 0 0 [6,2,1,7,7,4])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 5) (DF 8) (DF 1) (DF 1) (DF 5) (DF 3) (SB (SW 1764 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 7) (DF 0) (SB (SW 1538 1 2 0 0 [0,3,4,1,7,6])) (DF 1) (DF 7) (DF 0) (DF 0) (SB (SW 740 1 2 0 0 [0,1,7,6])))
]
private theorem sl65_ok : checkNarSlice certNarTbl 7628 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3869 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7154 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7155 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 5093 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7144 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7153 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7126 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5117 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1)))))) (DL 0))) (DF 2) (SB (SW 1762 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1776 0 1 0 0 [6,6,2,1,7,4,5])) (DG 5 0)) (DL 7)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 8) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1168 0 2 0 0 [3,1,2,4,4,6])) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 82 0 0 0 0 [3,4,2])) (DG 1 0)) (DL 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 3) (SB (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (SB (SW 1493 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 2) (DF 1) (DF 7) (DF 0) (DF 0) (DF 2))
]
private theorem sl66_ok : checkNarSlice certNarTbl 7629 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3851 0 2 1 0 [0,2,1,7,8,4,5])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (BP 1 (BS 2 (BP 2 (DN (SW 7146 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5091 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (SB (SW 1270 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 315 0 2 0 0 [3,2,4])) (DR 4)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 5) (DF 1)) (SB (SW 1167 0 1 0 0 [6,2,1,7,7,4])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 1421 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 7156 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7169 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1765 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1783 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1)))) (DL 0)))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))) (DF 1)) (DF 4) (DF 0) (DF 1) (DF 1) (SB (SW 1120 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl67_ok : checkNarSlice certNarTbl 7630 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 7149 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5074 0 1 2 0 [0,1,2,3,4,5,7,8]))))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 4) (DF 0) (SB (SW 1112 1 2 0 0 [0,3,4,1,6])) (DF 1) (DF 4) (DF 0) (DF 0) (SB (SW 773 1 2 0 0 [0,3,4,1]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 5097 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 7150 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 5114 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1168 0 2 0 0 [3,1,2,4,4,6])) (DG 2 1))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (SB (SW 1764 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 2) (DF 1) (DF 4) (DF 0) (DF 0) (DF 2))
]
private theorem sl68_ok : checkNarSlice certNarTbl 7632 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2851 0 2 1 0 [0,2,1,7,8,4])) (DG 5 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7151 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5096 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 315 0 2 0 0 [3,2,4])) (DR 4)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 1168 0 1 0 0 [6,2,1,7,7,4])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 1) (DF 4) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3870 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 5098 0 2 1 0 [0,2,1,6,7,8,4,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5098 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 7152 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 5075 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (SB (SW 1765 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1777 0 1 0 0 [6,6,2,1,7,4,5])) (DG 1 1)) (DL 7)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1765 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1777 0 2 0 0 [3,3,1,2,4,6,7])) (DG 2 1)) (DL 4)) (DG 1 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1092 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 1) (DF 1) (DF 4) (DF 0) (DF 0) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 7634 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 7114 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3828 0 1 2 0 [0,1,2,4,5,7,8]))))) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1465 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7115 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 7) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7118 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5064 0 1 2 0 [0,1,2,3,4,5,7,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 5064 0 2 1 0 [0,2,1,6,7,8,4,5])) (DN (SW 3838 0 1 2 0 [0,1,2,4,5,7,8]))))))) (DL 0))) (DF 2) (SB (SW 1769 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1766 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 1769 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1766 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (SB (SW 1513 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (SB (SW 1862 1 2 0 0 [0,0,3,4,1,1,7])) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl70_ok : checkNarSlice certNarTbl 7636 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 7119 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 5067 0 2 1 0 [0,2,1,6,7,8,4,5]))))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 7) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 7120 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5065 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))))) (DL 0))) (SB (SW 1336 0 1 0 0 [6,6,2,1,7,4])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1747 2 0 0 0 [4,7,6,3,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)) (SB (SW 1421 2 1 0 0 [1,6,7,0,4,3])) (DF 0) (DF 1) (SB (SW 721 2 1 0 0 [1,0,0,4])) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7121 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5068 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 2 0))))) (DL 0))) (SB (SW 1337 0 1 0 0 [6,6,2,1,7,4])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 7639 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5099 0 1 2 0 [0,1,2,4,5,6,7,8])) (DN (SW 3856 0 1 2 0 [0,1,2,4,5,7,8]))) (BP 2 (DN (SW 7157 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3854 0 1 2 0 [0,1,2,4,5,7,8])))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 392 0 1 0 0 [6,1,5])) (SB (SW 688 0 1 0 0 [6,2,1,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1074 0 1 0 0 [6,2,1,7,4])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1759 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1759 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5100 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 7158 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 1483 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1571 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1783 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl72_ok : checkNarSlice certNarTbl 7642 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5111 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 5 1)) (BP 2 (DN (SW 5106 0 2 1 0 [0,2,1,7,8,3,4,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 5107 0 2 1 0 [0,2,1,7,8,3,4,5])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 5106 0 1 2 0 [0,1,2,4,5,6,7,8])) (DN (SW 5107 0 1 2 0 [0,1,2,4,5,6,7,8]))) (BP 2 (DN (SW 7159 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7160 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 7160 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 3866 0 1 2 0 [0,1,2,4,5,7,8])))))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 5) (SB (SW 1390 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1336 0 1 0 0 [6,6,2,1,7,4])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2) (SB (SW 1759 0 1 0 0 [6,6,2,1,7,4,5])) (DF 2)) (DF 5) (SB (SW 1390 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 1336 0 2 0 0 [3,3,1,2,4,6])) (DR 4))) (DG 1 0)) (DL 0))) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (DN (SW 91 0 0 0 0 [3,4,2])) (DG 1 0)) (DL 0)))) (DF 2))) (DF 1) (SB (SW 1759 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 1) (SB (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl73_ok : checkNarSlice certNarTbl 7644 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 3524 1 0 2 0 [4,5,6,1,3,7,8]))))))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3418 1 0 2 0 [4,5,1,2,8,7]))) (BP 2 (DG 2 1) (DN (SW 3370 2 0 1 0 [7,8,2,1,5,4]))))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 1 0 2 0 [4,5,1,2,8,7]))) (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,8,7,1,2])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6608 1 2 0 0 [3,5,4,6,8,7,0,1,2]))))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 1) (SB (SW 1909 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0) (DF 4) (DF 0) (DF 1) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6]))))))))) (SB (SW 1208 1 0 0 0 [7,5,4,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (SB (SW 1208 2 0 0 0 [4,7,6,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DG 7 0))) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 6) (BP 2 (DG 5 1) (DN (SW 3527 2 1 0 0 [6,8,7,5,4,3,1])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 4741 0 1 2 0 [0,1,2,3,5,6,7,8]))))))))) (DF 7) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1))
]
private theorem sl74_ok : checkNarSlice certNarTbl 7645 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 5420 1 0 2 0 [3,4,5,0,1,2,8,7]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 3571 0 1 2 0 [0,1,2,3,4,5,7]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (SB (SW 42 1 0 0 0 [3,5])) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (SB (SW 42 2 0 0 0 [5,7])) (DF 1) (DF 1) (DF 5) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1358 1 2 0 0 [0,3,4,1,1,7])) (DF 1) (DF 0) (SB (SW 1762 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DN (SW 7654 1 0 2 0 [3,4,5,0,1,2,6,8,7])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1918 0 1 0 0 [6,6,2,1,3,7,4,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1172 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 5) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 0) (SB (SW 1765 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6629 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (SB (SW 1920 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 1)) (SB (SW 1145 1 0 0 0 [7,3,5,4,6,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1145 2 0 0 0 [4,5,7,6,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl75_ok : checkNarSlice certNarTbl 7648 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 4784 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (SB (SW 1762 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (SB (SW 42 2 0 0 0 [5,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 3574 0 2 1 0 [0,2,6,8,3,4,5]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (SB (SW 642 1 2 0 0 [0,4,7,6])) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DN (SW 3573 0 1 2 0 [0,1,2,4,5,6,8])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (SB (SW 1765 1 0 0 0 [7,7,5,4,6,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1765 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 1)) (SB (SW 1092 0 2 0 0 [3,1,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 7651 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 5455 1 0 2 0 [3,4,5,0,1,2,6,7]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2970 1 2 0 0 [3,5,4,6,7,0]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 2394 1 2 0 0 [3,5,4,6,7]))))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (SB (SW 1754 1 2 0 0 [0,0,3,4,1,7,6])) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DG 5 1)))) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 5421 1 0 2 0 [3,4,5,0,1,2,8,7])))))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DN (SW 2601 1 0 2 0 [4,5,1,2,7])))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 5) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 5) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (SB (SW 756 1 2 0 0 [0,3,4,1])) (DF 1) (DF 0) (SB (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 1) (DF 1))
]
private theorem sl77_ok : checkNarSlice certNarTbl 7654 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5022 1 0 2 0 [4,6,5,2,1,3,7,8])) (DG 8 0)) (DL 7)) (BS 2 (DG 8 1) (DL 7))) (DL 4))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1332 1 2 0 0 [2,0,4,5,1,6])) (DG 6 0)) (DL 5)) (BS 2 (DG 6 1) (DL 5))) (DL 2))))) (DF 8) (DF 7) (DF 8) (DF 3) (DF 7) (DF 3) (DF 7) (DF 8)) (DF 6) (DF 4) (DF 8) (DF 2) (DF 4) (DF 2) (DF 4) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5027 1 0 2 0 [4,5,6,2,1,3,7,8])) (DG 6 1)) (DG 6 0)) (BS 2 (DG 6 0) (DG 6 0))) (DL 4))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1721 1 2 0 0 [2,0,3,4,5,1,6])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 2))))) (DF 6) (DF 6) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6) (DF 6)) (DF 6) (DF 4) (DF 6) (DF 2) (DF 4) (DF 2) (DF 4) (DF 6)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5023 1 0 2 0 [3,5,4,2,1,6,8,7])) (DG 8 0)) (DL 6)) (BS 2 (DG 8 1) (DL 6))) (DL 3))) (DL 1))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1333 1 2 0 0 [1,0,3,4,6,5])) (DG 6 0)) (DL 4)) (BS 2 (DG 6 1) (DL 4))) (DL 1))))) (DF 8) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 5) (DF 3) (DF 8) (DF 2) (DF 3) (DF 2) (DF 3) (DF 8)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6278 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)) (BS 2 (DG 8 1) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl78_ok : checkNarSlice certNarTbl 7658 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 383 2 0 0 0 [5,8,6])) (DG 6 0))) (DG 3 0)))) (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 736 2 0 0 0 [5,8,6,1])) (DG 6 0))) (DG 3 0)))))) (SB (SW 1847 2 1 0 0 [3,6,4,5,0,2,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,5])) (DG 2 1)) (BP 2 (DN (SW 2020 1 2 0 0 [5,4,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2020 2 1 0 0 [8,7,4])) (DG 2 1)) (BP 2 (DN (SW 3363 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1))) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 980 0 1 0 0 [6,1,3,7,4])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 980 0 2 0 0 [3,2,4,4,6])) (DF 1) (DF 1) (DF 1)) (SB (SW 1149 1 2 0 0 [2,0,3,4,1,6])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DR 6) (DN (SW 3463 0 1 2 0 [1,2,4,5,7,8]))))))))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl79_ok : checkNarSlice certNarTbl 7662 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 3463 0 1 2 0 [1,2,4,5,6,7]))))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 3463 0 1 2 0 [1,2,4,5,6,7]))))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 3463 0 1 2 0 [1,2,4,5,6,7]))))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 3419 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 3443 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (SB (SW 1561 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl80_ok : checkNarSlice certNarTbl 7665 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 3443 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2674 1 0 2 0 [3,5,4,6,1,2]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (SB (SW 1348 0 2 0 0 [3,0,1,2,4,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (SB (SW 842 1 0 0 0 [7,7,4,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 1192 1 2 0 0 [0,0,4,3,5,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 7670 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 2631 0 1 2 0 [0,1,2,3,4,8])) (DG 8 0))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 71 0 0 0 0 [7,0,3])) (DF 3) (DF 3) (SB (SW 180 0 0 0 0 [7,0,7,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 1025 1 2 0 0 [2,0,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 7672 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 496 0 2 0 0 [1,3,8])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 7 0)) (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 7 0))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,6])) (DG 8 0)) (BP 2 (DN (SW 2631 0 1 2 0 [0,1,2,3,4,8])) (DG 8 0))) (DR 4))) (DR 0)))) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1 1 0 0 0 [2,0])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 3) (SB (SW 71 0 0 0 0 [6,0,3])) (DF 3) (DF 3) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 3) (DF 8) (DF 3))
]
private theorem sl83_ok : checkNarSlice certNarTbl 7673 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 1 2 0 0 [5,6,8])) (DG 6 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,4,5])) (DR 7)) (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,4,5])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 687 0 1 0 0 [0,3,4,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 66 0 0 0 0 [1,3])) (DR 4))) (DR 0))))) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 180 2 0 0 0 [4,5,4,6])) (DF 2) (DF 2) (SB (SW 180 2 0 0 0 [4,5,4,6])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 180 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (SB (SW 180 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 7674 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1)) (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1)) (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 8 0)) (BP 2 (DN (SW 2632 0 1 2 0 [0,1,2,3,5,8])) (DG 8 0))) (DG 5 0))) (DR 0)))) (DF 0) (SB (SW 176 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 50 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 71 0 0 0 0 [7,0,3])) (DF 3) (DF 3) (SB (SW 180 0 0 0 0 [7,0,7,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 5) (DF 2))
]
private theorem sl85_ok : checkNarSlice certNarTbl 7675 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 497 1 2 0 0 [5,6,8])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 524 0 2 0 0 [0,1,3,8])) (DG 8 0))) (DR 4))) (DR 0)))) (DF 3) (SB (SW 180 0 0 0 0 [7,0,7,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 496 0 1 0 0 [1,2,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1))) (DG 5 0)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 415 2 1 0 0 [7,8,5])) (DR 7))) (DG 5 0))) (DR 0)))) (DF 3) (TR (D (BS 0 (BP 0 (DG 3 0) (DR 0)) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 50 1 0 0 0 [7,5])) (DG 5 0))) (DR 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 7676 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [8,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [5,2])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [8,6])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,4,5])) (DG 8 0)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (SB (SW 1029 0 2 0 0 [0,2,3,5,6])) (DF 2) (DF 2) (SB (SW 45 2 0 0 0 [4,6])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 180 1 0 0 0 [0,2,0,3])) (DF 0) (DF 0) (SB (SW 45 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2020 0 1 2 0 [2,3,6])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 6306 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 140 2 0 0 0 [5,6,5])) (DF 2) (DF 4) (DF 2)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 140 2 0 0 0 [1,5,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 7678 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 2 0 1 0 [7,8,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 0 0 0 [4,5,2])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,5])) (DR 6)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 6307 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 2) (SB (SW 71 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (SB (SW 180 0 0 0 0 [4,0,4,1])) (DF 2) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 140 2 0 0 0 [1,4,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 7680 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 496 0 1 0 0 [1,2,4])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DR 6)) (BP 2 (DN (SW 218 1 0 0 0 [4,2])) (DR 6))) (DG 2 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DG 5 1)) (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,7])) (DR 6)) (BP 2 (DN (SW 809 0 1 0 0 [0,1,2,3,4])) (DR 6))) (DR 3))) (DR 0)))) (DF 5) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 5) (DF 5) (SB (SW 180 0 0 0 0 [6,0,6,1])) (DF 5) (DF 6) (DF 5)) (DF 2) (SB (SW 180 2 0 0 0 [3,4,3,6])) (DF 2) (DF 2) (SB (SW 180 2 0 0 0 [3,4,3,6])) (DF 2) (DF 3) (DF 2)) (DF 0) (SB (SW 180 1 0 0 0 [0,1,0,2])) (DF 0) (DF 0) (SB (SW 180 1 0 0 0 [0,1,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 754 1 0 0 0 [4,6,5,2]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 404 1 0 0 0 [4,5,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 7) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 7681 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 3218 1 2 0 0 [4,6,5,8,7,2]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 404 1 0 0 0 [4,5,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 754 1 0 0 0 [4,6,5,2])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [4,5,1])) (DN (SW 404 1 0 0 0 [4,5,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 46 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 3218 1 2 0 0 [4,6,5,8,7,2])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 1 0 0 0 [4,5,1])) (DN (SW 404 1 0 0 0 [4,5,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 46 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 7683 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 3218 2 1 0 0 [6,8,7,5,4,3])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 404 2 0 0 0 [6,7,1])) (DN (SW 461 1 0 0 0 [5,4,1]))) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 2 0 0 0 [1,4])) (DF 0) (DF 0) (SB (SW 30 2 0 0 0 [1,4])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 6 1) (DN (SW 754 1 0 0 0 [3,5,4,2]))) (DG 6 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 1) (DN (SW 404 1 0 0 0 [3,4,1]))) (DG 6 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 7 0) (DN (SW 754 1 0 0 0 [3,5,4,2]))) (DL 6))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 6 0) (DN (SW 404 1 0 0 0 [3,4,1]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 8) (DF 6) (DF 6) (DF 7) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 7686 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4411 1 2 0 0 [3,4,5,6,8,7,2]))) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 404 2 0 0 0 [6,7,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 2446 1 2 0 0 [3,5,8,7,2]))) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 404 1 0 0 0 [3,4,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 106 1 0 0 0 [1,0,1])) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3015 2 1 0 0 [6,8,7,4,3,2]))) (DG 5 0))) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 404 2 0 0 0 [6,7,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 0) (SB (SW 669 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (SB (SW 636 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2))
]
private theorem sl92_ok : checkNarSlice certNarTbl 7689 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 754 1 0 0 0 [3,5,4,2]))) (DG 6 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 1) (DN (SW 404 1 0 0 0 [3,4,1]))) (DG 6 0)) (BS 2 (BP 2 (DG 6 1) (DN (SW 461 2 0 0 0 [8,7,1]))) (DG 6 0))) (DG 2 0)) (DR 0)))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 7 0) (DN (SW 754 1 0 0 0 [3,5,4,2]))) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DN (SW 404 1 0 0 0 [3,4,1]))) (DL 6)) (BS 2 (BP 2 (DG 6 0) (DN (SW 461 2 0 0 0 [8,6,1]))) (DL 6))) (DG 2 0)) (DR 0)))) (DF 8) (DF 6) (DF 6) (DF 7) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4411 1 2 0 0 [3,4,5,6,8,7,2]))) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 404 2 0 0 0 [6,7,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 404 2 0 0 0 [6,7,1]))) (DG 5 0))) (DG 2 0)) (DR 0)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 7692 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 3338 2 0 1 0 [8,6,7,1,2,4]))) (DG 5 0)))) (DR 0)))) (DF 0) (SB (SW 203 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7661 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [8,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [8,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [8,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (SB (SW 45 2 0 0 0 [4,7])) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 45 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl94_ok : checkNarSlice certNarTbl 7695 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DN (SW 2081 0 2 1 0 [2,1,5])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 233 1 0 0 0 [3,4,1])) (DG 2 1)) (BP 2 (DN (SW 233 1 0 0 0 [3,4,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1)) (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 5 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 6328 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,4,5,7,8])) (DR 6))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1561 0 1 0 0 [6,2,1,7,4,5])) (DR 3))) (DR 0))))) (DF 2) (DF 6) (DF 2)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1 0 0 0 0 [0,3])) (DR 4)) (BP 2 (DG 7 0) (DR 4))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 5) (DF 2))) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1 1 0 0 0 [2,0])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))) (DF 0) (DF 0) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 7698 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0))) (DR 3))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 49 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 6325 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3366 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1561 1 2 0 0 [0,3,4,1,6,5])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1410 0 2 0 0 [0,3,2,4,6,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 71 1 0 0 0 [7,3,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7664 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 7699 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7666 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7665 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3217 1 2 0 0 [3,5,4,6,7,1]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3378 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 3218 1 2 0 0 [3,5,4,8,6,1]))) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3378 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [2,0,2])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl97_ok : checkNarSlice certNarTbl 7703 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3368 1 2 0 0 [5,3,7,6,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 2591 1 2 0 0 [5,3,6,1,2])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6391 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6390 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DR 6)) (DG 5 0)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 5) (DF 5) (SB (SW 159 1 0 0 0 [2,7,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 6478 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 1) (DF 1) (SB (SW 1825 2 0 0 0 [4,3,6,5,2,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl98_ok : checkNarSlice certNarTbl 7707 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5419 0 2 1 0 [0,2,1,6,7,8,4,5])) (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2]))) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,4,5,7,8]))) (DG 2 0))))))) (SB (SW 1925 0 1 0 0 [0,6,2,1,3,7,4,5])) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 699 0 1 0 0 [6,2,1,7]))) (DL 7))) (DL 6)))) (DF 2) (DF 2) (SB (SW 1909 0 1 0 0 [6,6,2,1,7,7,4,5]))) (SB (SW 1207 0 2 0 0 [3,1,2,4,6,7])) (DF 5) (DF 3) (SB (SW 719 2 0 0 0 [4,6,3,1])) (DF 5) (SB (SW 1518 0 2 0 0 [3,1,2,4,6,7])) (DF 3) (SB (SW 315 0 2 0 0 [3,2,4]))) (SB (SW 1207 1 2 0 0 [0,3,4,1,7,6])) (DF 2) (DF 0) (SB (SW 719 2 1 0 0 [1,7,0,3])) (DF 2) (SB (SW 1518 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (SB (SW 315 1 2 0 0 [0,4,1])))
]
private theorem sl99_ok : checkNarSlice certNarTbl 7711 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 396 2 0 0 0 [6,8,7])) (DG 7 0)))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 469 2 0 0 0 [8,7,1])) (DG 7 0)))) (DL 3))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3)) (SB (SW 163 1 0 0 0 [0,1,2])) (DF 1) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DG 8 0)) (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (DR 0)))) (DF 8) (SB (SW 4 0 0 0 0 [7,1])) (DF 3) (DF 3) (DF 8) (DF 8) (SB (SW 38 0 0 0 0 [7,1])) (DF 3)) (DF 5) (SB (SW 7 2 0 0 0 [5,7])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 24 2 0 0 0 [5,7])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1531 1 2 0 0 [0,3,2,4,1,6])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5233 2 0 1 0 [7,8,0,3,1,2,4,5])) (DR 7)) (BP 2 (DN (SW 7673 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DR 7))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DR 5)) (BP 2 (DN (SW 71 2 0 0 0 [1,5,6])) (DR 5))))))) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3)) (DF 5) (SB (SW 4 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 38 0 0 0 0 [4,1])) (DF 2))
]
private theorem sl100_ok : checkNarSlice certNarTbl 7712 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))))) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3)) (DF 5) (SB (SW 4 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 38 0 0 0 0 [4,1])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1111 1 2 0 0 [0,3,1,6,5])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5233 2 0 1 0 [6,7,0,3,1,2,4,5])) (DR 6)) (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6))))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 3 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DR 4)) (BP 2 (DN (SW 71 2 0 0 0 [1,4,5])) (DR 4))))))) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (SB (SW 209 0 0 0 0 [0,0,6,1,3])) (DF 3)) (DF 5) (SB (SW 4 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 38 0 0 0 0 [4,1])) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7675 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0))))) (DR 0)))) (DF 5) (SB (SW 4 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 5) (DF 5) (SB (SW 38 0 0 0 0 [4,1])) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 209 0 0 0 0 [0,0,6,1,3])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1111 1 2 0 0 [0,3,1,6,4])) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 7715 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)))) (DR 0)))) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,6,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 8) (DF 2) (DF 2) (DF 5) (DF 5) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5232 1 0 2 0 [4,5,6,0,2,1,3,8])) (DG 6 1)) (BP 2 (DN (SW 7680 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 7679 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (BP 2 (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7))) (DR 4))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1364 1 2 0 0 [2,0,3,4,1,6])) (DG 4 1)) (BP 2 (DN (SW 71 2 0 0 0 [1,5,6])) (DG 4 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DR 5)) (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DR 5))) (DR 2))))) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2))
]
private theorem sl102_ok : checkNarSlice certNarTbl 7718 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 6 1)) (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DR 4))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 4 1)) (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 4 1))) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DG 5 0))) (DR 2))))) (DF 0)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 7 0)) (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,6,8])) (DG 7 0))) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DR 4))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 5 0)) (BP 2 (DN (SW 176 2 0 0 0 [1,4,6])) (DG 4 0))) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DG 6 0)) (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DG 4 0))) (DR 2))))) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 209 0 0 0 0 [0,0,6,1,3])) (DF 3))
]
private theorem sl103_ok : checkNarSlice certNarTbl 7720 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 7)) (BP 2 (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7))) (DR 4))) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DR 4)) (BP 1 (DN (SW 687 0 1 0 0 [0,3,4,6])) (DR 4))) (DR 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 6 0) (DR 5)) (BP 2 (DN (SW 180 2 0 0 0 [4,5,4,6])) (DR 5))) (DR 0)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DG 3 0) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DR 5)) (BP 2 (DN (SW 180 1 0 0 0 [0,2,0,3])) (DR 5))) (DR 2)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0))) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1545 1 2 0 0 [0,3,2,4,1,6])) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 7722 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8]))) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 176 2 0 0 0 [1,5,6]))) (DL 1)) (DR 2)) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 71 1 0 0 0 [0,2,3]))) (DL 1)) (DR 2))))) (DF 0)) (SB (SW 1424 0 1 0 0 [0,7,3,2,4,6])) (DF 3) (SB (SW 38 0 0 0 0 [7,1])) (DF 3) (DF 8) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3]))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5233 1 0 2 0 [4,5,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0)) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 4 1)) (DL 1)) (DR 2)) (BP 1 (BS 2 (BP 2 (DN (SW 71 1 0 0 0 [0,2,3])) (DG 5 0)) (DL 1)) (DR 2))))) (DF 0)) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2))
]
private theorem sl105_ok : checkNarSlice certNarTbl 7724 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)) (DG 5 0))) (DR 0)))) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,6,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DR 6)) (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6))) (DR 3))) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3))) (DR 0))))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DG 2 0) (DR 1)) (BP 1 (BS 2 (BP 2 (DG 6 0) (DR 4)) (BP 2 (DN (SW 180 1 0 0 0 [0,1,0,2])) (DR 4))) (DR 1)))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 7726 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3))) (DR 0)))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DR 3)) (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3))) (DR 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DG 2 0) (DR 1)) (BP 1 (BS 2 (BP 2 (DN (SW 180 1 0 0 0 [0,1,0,2])) (DR 4)) (DG 3 0)) (DR 1)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0))) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,6,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 1425 0 2 0 0 [0,4,2,3,5,7])) (DF 2) (DF 8) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)))) (DF 3) (DF 3) (SB (SW 209 0 0 0 0 [0,0,7,1,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (SB (SW 209 0 0 0 0 [0,0,4,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 7728 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DN (SW 180 0 0 0 0 [6,0,6,1])) (DR 3)) (DG 2 0)) (DR 0))))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [3,4,3,6])) (DR 4)) (DL 3)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1046 1 2 0 0 [1,0,2,4,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4814 2 1 0 0 [6,8,7,4,5,0,3,1])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4889 1 2 0 0 [4,6,5,7,8,0,3,1])) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 746 2 0 0 0 [6,8,7,1])) (DG 7 0))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 6) (DF 6) (DF 5)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 55 0 0 0 0 [3,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 7731 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4371 2 1 0 0 [6,8,7,5,4,3,1])) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 7399 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 7398 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5224 0 2 1 0 [0,1,3,2,6,7,8,5])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3936 0 1 2 0 [0,1,2,5,6,7,8])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 7735 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3936 0 1 2 0 [0,1,2,5,6,7,8])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 55 0 0 0 0 [4,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3284 2 1 0 0 [6,8,7,5,4,2])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5223 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 4 0)) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DR 6)) (DG 2 0)))) (DR 0)))) (DF 2) (DF 2) (SB (SW 1906 0 1 0 0 [0,6,2,1,7,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0)) (DF 4) (DF 5) (DF 1) (DF 1) (DF 4) (DF 4) (DF 5) (DF 1))
]
private theorem sl110_ok : checkNarSlice certNarTbl 7740 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 3 0)) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0)))) (DR 0)))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 3 0)) (BP 1 (DG 4 0) (DN (SW 176 1 0 0 0 [6,4,3])))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2])))) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 4) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7413 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (BP 2 (DG 2 1) (DN (SW 5228 0 2 1 0 [0,2,1,6,8,7,4,5])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (BP 2 (DG 2 1) (DG 5 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1054 0 1 0 0 [6,2,1,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2))
]
private theorem sl111_ok : checkNarSlice certNarTbl 7744 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7412 0 2 1 0 [0,2,1,5,6,8,7,3,4]))) (BP 2 (DG 2 1) (DN (SW 5226 0 2 1 0 [0,2,1,5,6,8,7,4])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1054 0 1 0 0 [5,2,1,6,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5225 0 2 1 0 [0,2,1,6,8,7,4,5])) (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7]))) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1729 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)) (SB (SW 1424 0 1 0 0 [0,6,2,1,3,5])) (DF 2) (SB (SW 181 0 0 0 0 [0,0,6,2])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])))
]
private theorem sl112_ok : checkNarSlice certNarTbl 7746 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,7,8,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DR 6)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3418 0 2 1 0 [2,1,6,7,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3370 0 2 1 0 [2,1,6,7,4,5])) (DG 5 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,3,4,1,6,5])) (DF 0)) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl113_ok : checkNarSlice certNarTbl 7748 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3370 1 2 0 0 [5,3,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DR 6)) (DG 2 0)) (DG 4 0))) (DR 0)))) (DF 2) (DF 2) (SB (SW 1551 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0)) (DG 3 0))) (DR 0)))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DN (SW 176 1 0 0 0 [6,4,3])) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (DN (SW 71 0 0 0 0 [5,0,2])) (DG 3 0))) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5120 1 2 0 0 [3,5,6,4,8,0,1,2]))) (DG 6 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 6 1)) (DG 6 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (SB (SW 91 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 589 2 0 0 0 [4,5,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1))
]
private theorem sl114_ok : checkNarSlice certNarTbl 7750 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3379 1 2 0 0 [5,4,7,6,1,2]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (SB (SW 589 2 0 0 0 [4,6,3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 91 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7416 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (SB (SW 692 0 2 0 0 [0,3,2,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 2 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7417 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 6 1)) (DG 6 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (SB (SW 2 1 0 0 0 [3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 2 2 0 0 0 [5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1))
]
private theorem sl115_ok : checkNarSlice certNarTbl 7753 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5236 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 335 0 1 0 0 [0,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 335 0 2 0 0 [0,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7421 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 2 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 335 0 1 0 0 [0,6,7])) (DF 2) (DF 2) (DF 2)) (SB (SW 1367 0 2 0 0 [3,0,1,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 5238 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 2 1 0 0 0 [2,7])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 335 0 2 0 0 [0,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl116_ok : checkNarSlice certNarTbl 7756 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7423 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 2 1 0 0 0 [2,7])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 2 2 0 0 0 [4,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7424 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DG 5 1)) (DG 5 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 2 1 0 0 0 [2,7])) (DF 5) (DF 5) (DF 5)) (SB (SW 1367 0 2 0 0 [2,0,1,3,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 298 0 2 0 0 [0,2,6])) (DG 2 1)) (BP 2 (DN (SW 325 2 0 0 0 [6,7,2])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 325 0 2 0 0 [0,2,7])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,3,5,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl117_ok : checkNarSlice certNarTbl 7759 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7428 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 5 0))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 5 0))) (DR 0)))) (DF 2) (SB (SW 172 1 0 0 0 [3,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 3) (SB (SW 51 2 0 0 0 [4,5])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4785 2 0 1 0 [6,7,8,0,2,1,5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,7,8,4,5])) (DG 5 1)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (SB (SW 1596 0 1 0 0 [0,6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3563 2 1 0 0 [6,8,7,5,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,7,8])) (DR 6)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 1729 0 1 0 0 [0,6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0)) (SB (SW 1425 0 2 0 0 [0,3,1,2,5,7])) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])))
]
private theorem sl118_ok : checkNarSlice certNarTbl 7762 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 5233 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7672 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DR 5)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DN (SW 176 1 0 0 0 [6,4,3]))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 71 0 0 0 0 [5,0,2]))) (DG 1 0)) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1430 0 2 0 0 [0,1,2,3,4,6])) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [4,3,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5233 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7672 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [4,5,6])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (BS 2 (BP 2 (DN (SW 71 0 0 0 0 [3,0,1])) (DG 5 0)) (DG 2 0)) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 7765 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,7,8])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (SB (SW 159 2 0 0 0 [5,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3563 1 2 0 0 [3,5,4,7,6,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (SB (SW 1594 0 2 0 0 [0,3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0)) (DF 2) (DF 2) (SB (SW 159 1 0 0 0 [3,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6375 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,7,3])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 84 0 0 0 0 [0,4,2])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 7767 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6383 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 6) (SB (SW 26 0 0 0 0 [6,0])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 3) (SB (SW 26 2 0 0 0 [3,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6398 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4709 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 4709 0 2 1 0 [0,1,3,2,7,8,4,5])) (DN (SW 6439 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (SB (SW 4 0 0 0 0 [0,3])) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 8) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (SB (SW 828 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4709 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 6439 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 7770 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4709 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (DG 7 1)) (BS 2 (BP 2 (DN (SW 6439 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6401 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6427 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DL 7))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (BS 2 (BP 2 (DG 3 1) (DN (SW 6425 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (SB (SW 237 1 2 0 0 [0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 7773 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6410 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4726 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1)))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1174 0 1 0 0 [0,3,2,6,4,5])) (DN (SW 537 0 1 0 0 [0,3,2,6]))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0)))) (DF 3)) (DF 7) (DF 5) (DF 2) (DF 2) (DF 5) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6434 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 6) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6435 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6433 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,7])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 7776 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6436 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DL 5)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,5])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6437 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6438 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6439 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6426 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl124_ok : checkNarSlice certNarTbl 7780 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6424 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6427 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DL 7)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6425 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DL 6)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6430 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 183 1 0 0 0 [4,6,6,5])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4718 0 2 1 0 [0,1,3,2,6,8,7,5])) (DG 3 1)) (DL 6)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 537 0 1 0 0 [0,3,2,6])) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 7785 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6440 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 4726 0 1 2 0 [0,1,2,3,4,6,7,8])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 6) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6442 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,3])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6444 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7671 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 6 0)) (DR 4)) (DL 4)) (DR 0)) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 22 1 0 0 0 [0,2])) (DG 4 1)) (DG 4 0)) (DR 2)) (DL 2)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2))
]
private theorem sl126_ok : checkNarSlice certNarTbl 7790 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6420 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 7 1))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 84 0 0 0 0 [0,6,3]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6421 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 6 0))) (DL 4)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 163 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6422 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 84 0 0 0 0 [0,7,3]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 7794 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6423 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 6))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 84 0 0 0 0 [0,6,3]))) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7672 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 6428 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)))) (DL 3)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 183 0 0 0 0 [0,6,6,1]))) (DL 3)) (DR 0)) (DL 0)))) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4713 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,7])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 3 0 0 0 0 [0,4])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 7798 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4714 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 84 0 0 0 0 [0,4,2])) (DG 3 1)) (BP 2 (DG 6 0) (DG 3 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,3])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6429 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,7,3])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [6,5])) (DG 3 1)) (DL 6)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4720 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [4,7])) (DG 2 1)) (DL 4)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 836 0 2 0 0 [0,2,3,4,6])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 7802 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6432 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DL 5)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 2 2 0 0 0 [4,3])) (DR 3)) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [3,6])) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6447 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 4728 0 2 1 0 [0,1,3,2,7,8,4,5])) (DG 3 1))))) (DR 0)) (DL 0))) (DF 3) (SB (SW 1441 0 1 0 0 [0,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4728 0 2 1 0 [0,1,3,2,7,8,4,5])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DG 3 0) (BP 2 (DN (SW 538 0 2 0 0 [0,2,3,5])) (DG 3 1))) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (SB (SW 55 1 0 0 0 [4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 7805 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4729 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 172 2 0 0 0 [5,4,7])) (DN (SW 51 2 0 0 0 [5,6])))) (DR 0)) (DL 0)))) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 6454 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 51 1 0 0 0 [3,5])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 51 2 0 0 0 [5,6])) (DR 4))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6391 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 6 1)) (DG 3 0)) (DR 4))) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 7808 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6390 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DR 6)) (DG 3 0)) (DR 4))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0)) (DR 4))) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1540 1 2 0 0 [2,0,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 7 0)) (DG 3 0)) (DR 4))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (SB (SW 1541 1 2 0 0 [2,0,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)) (DR 4))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3]))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1119 1 2 0 0 [2,0,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 7811 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0)) (DR 4))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1067 0 1 0 0 [0,6,3,2,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (SB (SW 1119 1 2 0 0 [2,0,1,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 6 1)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1400 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 7 0)) (DG 3 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (SB (SW 1401 1 2 0 0 [0,2,1,5,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 1393 1 0 0 0 [4,7,0,6,2,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (SB (SW 1017 1 2 0 0 [0,2,1,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 7815 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6472 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1018 1 2 0 0 [0,2,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6477 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (SB (SW 1018 1 2 0 0 [0,2,1,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 6452 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DN (SW 183 0 0 0 0 [0,5,5,1])) (DG 2 1))) (DR 0)) (DL 0)))) (DF 4)) (DF 2) (SB (SW 55 2 0 0 0 [4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6389 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 7819 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7674 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 7)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 180 2 0 0 0 [4,5,4,6])) (DR 5)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (SB (SW 1052 0 1 0 0 [0,3,2,4,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (SB (SW 1436 1 2 0 0 [2,0,3,4,5,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 7823 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,3,2,4,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7672 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 1691 0 1 0 0 [0,7,1,3,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7673 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 1433 0 1 0 0 [0,6,3,2,4,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl136_ok : checkNarSlice certNarTbl 7826 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 1435 0 1 0 0 [0,7,3,2,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3]))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1434 0 1 0 0 [0,6,3,2,7,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7681 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 6)) (DG 5 0)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 5) (SB (SW 1046 0 1 0 0 [0,6,1,3,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (SB (SW 1046 2 0 0 0 [4,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (SB (SW 1046 1 2 0 0 [1,0,2,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 7829 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7675 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (SB (SW 1045 0 1 0 0 [0,7,3,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 159 0 0 0 0 [0,7,3]))) (SB (SW 1044 0 2 0 0 [0,4,2,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,4,2]))) (DF 0) (DF 0) (SB (SW 1130 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6459 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DL 6)) (DR 2)) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 183 0 0 0 0 [0,6,6,1])) (DR 2)) (DL 2)) (DR 0)) (DL 0)))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 183 0 0 0 0 [0,2,2,1])) (DR 3)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6499 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,6])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 7832 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6497 0 2 1 0 [0,2,1,5,6,8,7,3,4])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,5,2])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4752 0 2 1 0 [0,2,5,6,8,7,4,3])) (DG 2 1)) (DL 5)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 3 0 0 0 0 [0,5])) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 7835 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6500 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,2])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3417 1 0 2 0 [4,5,1,2,8,7])) (DG 5 1)) (DG 5 0)) (DR 3)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 22 1 0 0 0 [0,2])) (DG 4 1)) (DG 4 0)) (DR 2)) (DL 2)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0))) (DR 3))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1)) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])))) (DR 3))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1)) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2))
]
private theorem sl140_ok : checkNarSlice certNarTbl 7839 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])))) (DG 4 0))) (DR 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 199 2 0 0 0 [1,5,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0)) (DG 2 0)) (DR 3))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1)) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1))
]
private theorem sl141_ok : checkNarSlice certNarTbl 7843 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6]))) (DG 2 0)) (DR 3))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1)) (DF 0) (DF 0) (SB (SW 201 1 0 0 0 [2,2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6492 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 3 0 0 0 0 [0,6]))) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6493 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 4 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 84 0 0 0 0 [0,5,2]))) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [4,5,1,2,7,6])) (DG 8 0)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl142_ok : checkNarSlice certNarTbl 7847 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DR 6)) (DG 2 0)))) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0)))) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 1090 1 2 0 0 [3,4,5,6,7]))) (DG 2 0)))) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 1405 2 1 0 0 [1,5,7,6,2,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 199 1 0 0 0 [6,3,3,5]))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1))
]
private theorem sl143_ok : checkNarSlice certNarTbl 7851 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6495 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 84 0 0 0 0 [0,6,2])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 84 0 0 0 0 [0,3,1])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4751 0 1 2 0 [0,1,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [3,7])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 3 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6496 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 3 0 0 0 0 [0,3])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 2 1 0 0 0 [3,7])) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 7855 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 6498 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 84 0 0 0 0 [0,2,1]))) (DL 4)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6503 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1092 1 2 0 0 [3,4,5,6,8])) (DG 2 1))))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 84 0 0 0 0 [0,6,2])) (DN (SW 51 1 0 0 0 [3,5])))) (DR 0)) (DL 0)))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3189 2 0 1 0 [5,8,6,7,3,4])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 1092 2 1 0 0 [5,8,7,3,4])) (DG 2 1))))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 172 1 0 0 0 [3,6,4])) (DN (SW 170 1 0 0 0 [3,6,4])))) (DR 0)) (DL 0)))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 7858 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3565 0 2 1 0 [0,2,1,6,7,4,5])) (DG 5 1)) (DG 2 0)) (DR 3))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 1541 1 2 0 0 [2,0,1,6,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,3,2,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1435 0 1 0 0 [0,6,2,1,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2]))) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,7,8])) (DR 6)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl146_ok : checkNarSlice certNarTbl 7861 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1433 0 1 0 0 [0,6,2,1,3,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2])))
]
private theorem sl147_ok : checkNarSlice certNarTbl 7865 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 1130 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1044 0 1 0 0 [0,6,2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 159 0 0 0 0 [0,6,2]))) (SB (SW 1044 0 2 0 0 [0,3,1,2,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 159 0 0 0 0 [0,3,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 6284 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3985 0 1 2 0 [0,1,2,4,5,7,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 80 0 0 0 0 [6,0,2])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl148_ok : checkNarSlice certNarTbl 7868 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6299 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 0) (DF 0) (SB (SW 1750 1 2 0 0 [2,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (DL 2))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4654 0 2 1 0 [0,2,1,6,8,7,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4654 1 2 0 0 [3,5,4,7,8,6,1,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 4757 0 2 1 0 [0,2,1,8,7,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 1114 1 2 0 0 [3,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (BP 2 (DN (SW 941 0 2 0 0 [3,0,1,2,4])) (DG 2 1))) (DR 0)) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 53 1 0 0 0 [3,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 7871 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3703 1 0 2 0 [4,0,2,1,3,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 2776 0 1 2 0 [0,1,2,4,5,7])) (DG 3 1)) (DL 7))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4823 1 2 0 0 [4,5,6,7,8,0,2,1])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DL 7))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4948 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 3 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)) (DL 7))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 5) (DF 2) (DF 2) (SB (SW 607 2 0 0 0 [5,7,4,3])) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4882 1 0 2 0 [4,5,6,0,2,1,3,7])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4961 0 1 2 0 [0,1,2,3,4,5,7,8]))))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 8) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 7874 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6900 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 8) (DF 5) (DF 2) (DF 2) (DF 8) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4845 1 2 0 0 [4,5,6,7,8,0,2,1])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,5])) (DG 3 1)))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 4883 1 0 2 0 [3,4,5,0,2,1,6,7])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2777 0 1 2 0 [0,1,2,6,7,8]))))) (DL 3)) (DR 0)) (DL 0))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 8) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,8,6,0,1])) (DN (SW 688 2 0 0 0 [5,8,6,1]))) (DG 4 0)) (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,8,6,0,1])) (DN (SW 688 2 0 0 0 [5,8,6,1]))) (DL 5))) (DL 3)) (DR 0)) (DL 0))) (SB (SW 38 0 0 0 0 [0,2])) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 88 1 0 0 0 [6,3,4])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl151_ok : checkNarSlice certNarTbl 7878 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 6901 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 688 0 1 0 0 [0,1,2,4]))))) (BP 1 (DG 4 0) (DG 4 0))) (DR 0)) (DL 0))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 4) (DF 2) (DF 2) (DF 8) (DF 4) (DF 4) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4960 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1)) (DL 7)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 2309 0 1 2 0 [0,1,2,5,7])) (DG 3 1)) (DG 6 0))) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (SB (SW 607 2 0 0 0 [5,7,4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 3691 1 2 0 0 [4,6,5,8,7,3,1]))) (DG 6 0))) (DL 4)) (DR 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7696 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl152_ok : checkNarSlice certNarTbl 7882 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4290 1 0 2 0 [4,5,1,3,7,6,8])) (DG 3 1)) (DG 7 1)) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3749 0 2 1 0 [0,1,3,7,8,4,5])) (DG 8 0))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4959 0 1 2 0 [0,1,2,4,5,6,7,8])) (DN (SW 3748 0 1 2 0 [0,1,2,4,5,6,8])))) (DG 2 1)) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6902 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 6) (DF 7) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 7 1) (BP 2 (DN (SW 4289 1 0 2 0 [3,4,5,1,6,7,8])) (DG 8 0))) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 6) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 7887 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,8,6,0,1])) (DN (SW 688 2 0 0 0 [5,8,6,1]))) (DG 4 0)) (DG 2 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 183 1 0 0 0 [6,3,3,4])) (DF 4) (DF 4) (DF 5) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 1) (BP 2 (DG 5 1) (DN (SW 3312 2 1 0 0 [8,7,6,4,3,1])))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,8,6,0,1])) (DN (SW 688 2 0 0 0 [5,8,6,1]))) (DG 4 0)) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1177 1 0 0 0 [6,3,5,0,2,1])) (DF 4) (DF 4) (DF 5) (DF 5) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6905 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2778 0 2 1 0 [0,1,3,2,7,8])))))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6906 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 7892 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6907 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6908 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 6909 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 2310 0 2 1 0 [0,1,6,7,8])))))) (DR 0)) (DL 0))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,8,6,0,1])) (DN (SW 688 2 0 0 0 [5,8,6,1]))) (DG 4 0)) (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,8,6,0,1])) (DN (SW 688 2 0 0 0 [5,8,6,1]))) (DL 5)))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 172 1 0 0 0 [6,3,4])) (DF 5) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 7 1) (BP 2 (DG 5 1) (DN (SW 4962 0 1 2 0 [0,1,2,3,4,5,6,7])))) (DG 4 0))) (DR 0)) (DL 0))) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2))
]
private theorem sl155_ok : checkNarSlice certNarTbl 7897 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [6,8,7,0,1])) (DN (SW 688 2 0 0 0 [6,8,7,1]))) (DL 6)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 869 2 0 0 0 [5,4,0,3,1])) (DN (SW 688 2 0 0 0 [4,7,6,1]))) (DL 5)) (DR 0)) (DL 0)))) (DF 2)) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 4596 1 0 2 0 [4,3,5,2,1,7,8])) (DG 8 0))))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 883 2 0 0 0 [5,8,6,0,1])) (DN (SW 688 2 0 0 0 [5,8,6,1]))) (DG 4 0)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 170 1 0 0 0 [6,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3128 2 0 1 0 [5,8,6,7,2,4])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl156_ok : checkNarSlice certNarTbl 7902 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 7161 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 7164 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (SB (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 6) (SB (SW 1054 0 1 0 0 [0,2,1,3,5])) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 4273 2 1 0 0 [5,8,7,6,4,2,1])) (DG 2 1)) (DL 5))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6926 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DL 3)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4279 1 0 2 0 [3,5,4,6,1,7,8])))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4281 1 0 2 0 [3,5,4,1,6,8,7])))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 7906 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6931 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 6932 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (DG 4 0))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 46 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 30 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl158_ok : checkNarSlice certNarTbl 7911 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2686 0 1 2 0 [0,1,2,3,5,8])) (DN (SW 2556 0 1 2 0 [1,2,3,5,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2556 0 2 1 0 [1,3,2,8,5])) (DN (SW 2287 0 1 2 0 [0,2,3,5,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2556 1 2 0 0 [5,6,4,8,1])) (DN (SW 2557 1 0 2 0 [5,4,6,1,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 3763 0 2 1 0 [0,3,2,7,8,4,5])) (DN (SW 2581 0 1 2 0 [1,2,3,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2686 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 2556 0 2 1 0 [1,3,2,8,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2556 1 2 0 0 [5,6,4,8,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 3763 0 2 1 0 [0,3,2,7,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 30 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 7916 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 574 0 2 0 0 [0,1,3,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 3 1)))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 7) (DF 4) (DF 4) (DF 4) (SB (SW 55 2 0 0 0 [4,7])) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 8) (DF 3)) (SB (SW 54 2 0 0 0 [1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2700 0 2 1 0 [0,3,2,7,8,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5]))) (DL 7)) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 6) (DF 3) (DF 7) (DF 3) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (SB (SW 153 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 6 0) (BP 2 (DG 3 1) (DN (SW 3620 0 1 2 0 [0,1,2,5,6,7,8])))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 688 0 1 0 0 [0,1,2,5])))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (SB (SW 153 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 7918 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 4826 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 8 0))) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 688 0 1 0 0 [0,1,2,4])) (DG 8 0))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 6) (DF 6) (DF 5)) (SB (SW 153 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4870 0 1 2 0 [0,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 597 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 5 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 905 0 2 0 0 [0,2,3,4,7])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (SB (SW 805 1 2 0 0 [0,2,3,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 6700 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 607 0 2 0 0 [0,1,5,6]))) (DG 4 0))) (BP 1 (DG 2 1) (DG 3 0)))) (DL 0))) (SB (SW 131 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3)) (SB (SW 39 2 0 0 0 [3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5))
]
private theorem sl161_ok : checkNarSlice certNarTbl 7921 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2689 0 1 2 0 [0,1,2,4,5,6])) (DG 5 1)) (DL 6)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4851 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 5 1)) (DL 6)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 722 2 0 0 0 [6,8,7,1])) (DG 5 1)) (DL 6)) (DG 2 1)))) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (SB (SW 84 2 0 0 0 [4,5,7])) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 888 0 1 0 0 [0,1,2,3,4])) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 6726 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 924 0 1 0 0 [0,1,2,3,4])) (DG 8 0)))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 201 2 0 0 0 [4,4,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DG 5 1)))) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 6727 0 1 2 0 [0,1,2,3,4,5,6,7,8])))))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 924 0 1 0 0 [0,1,2,3,4]))))))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2))
]
private theorem sl162_ok : checkNarSlice certNarTbl 7924 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6728 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (SB (SW 1460 0 1 0 0 [0,6,3,2,7,4])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,6,3])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6729 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1460 0 1 0 0 [0,6,3,2,7,4])) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 251 0 2 0 0 [0,3,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 2 0 0 [0,3,8])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 469 2 0 0 0 [8,7,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 577 2 0 0 0 [5,7,0,3])) (DF 2) (DF 2) (DF 2)) (SB (SW 1034 2 1 0 0 [1,0,2,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 7927 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 6735 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (SB (SW 1411 1 0 0 0 [7,4,0,6,2,3])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 105 0 0 0 0 [0,6,3])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (BP 2 (DN (SW 6739 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1411 1 0 0 0 [7,4,0,6,2,3])) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2056 0 2 1 0 [3,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6737 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 349 0 2 0 0 [4,3,5])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 7930 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4835 0 1 2 0 [0,1,2,3,4,5,7,8])) (DN (SW 4839 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4839 0 2 1 0 [0,1,3,2,7,8,4,5])) (DN (SW 6745 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 583 1 0 0 0 [4,5,0,1])) (DN (SW 583 1 0 0 0 [4,5,0,1]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 583 2 0 0 0 [7,8,0,1])) (DN (SW 926 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,4,5])) (DN (SW 583 0 2 0 0 [0,3,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,2,4,5])) (DN (SW 583 0 1 0 0 [0,2,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 1 2 0 0 [4,5,6,7,8])) (DN (SW 583 1 2 0 0 [4,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 927 0 1 0 0 [0,1,2,4,5])) (DN (SW 927 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 7933 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,3,5])) (DN (SW 885 0 1 0 0 [0,1,2,3,5]))) (DL 6)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,2,3,5])) (DN (SW 583 0 1 0 0 [0,2,3,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 583 1 0 0 0 [3,4,0,1])) (DN (SW 583 1 0 0 0 [3,4,0,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 2557 2 0 1 0 [8,6,7,1,5])) (DN (SW 926 0 1 0 0 [0,1,2,3,4]))) (DL 6))) (DG 2 0))) (DL 0))) (SB (SW 1685 0 1 0 0 [6,0,1,2,7,3,5])) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 885 0 1 0 0 [0,1,2,3,4])) (DN (SW 583 1 2 0 0 [3,5,6,8]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 583 0 1 0 0 [0,2,3,4])) (DN (SW 583 0 1 0 0 [0,2,3,4]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 583 2 0 0 0 [6,7,0,1])) (DN (SW 583 1 2 0 0 [3,5,6,8]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 583 2 0 0 0 [6,7,0,1])) (DN (SW 927 0 1 0 0 [0,1,2,3,4]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 7935 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2686 0 1 2 0 [0,1,2,3,5,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2556 1 2 0 0 [5,6,4,8,1]))) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 30 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 30 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6731 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2619 1 2 0 0 [4,6,5,8,2,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 873 1 2 0 0 [2,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6736 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6737 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 7937 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6738 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6739 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 198 0 0 0 0 [0,6,6,3])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6978 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 105 0 0 0 0 [0,4,2]))) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1447 0 1 0 0 [0,6,3,2,4,7])) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,6,3]))) (DG 2 0)) (DG 3 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 7941 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6980 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 1449 0 1 0 0 [0,7,3,2,5,6])) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 105 0 0 0 0 [0,7,3]))) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 1448 0 2 0 0 [0,4,2,3,5,7])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 105 0 0 0 0 [0,4,2]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6747 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1447 0 1 0 0 [0,6,3,2,4,7])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6748 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 1059 0 2 0 0 [0,4,2,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1449 0 1 0 0 [0,7,3,2,5,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 7944 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 6749 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 1057 0 2 0 0 [0,4,2,3,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1448 0 1 0 0 [0,6,3,2,7,5])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6750 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6750 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1059 0 1 0 0 [0,6,3,2,7])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6751 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 7947 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6751 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1057 0 1 0 0 [0,7,3,2,6])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1059 0 2 0 0 [0,4,2,3,5])) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3656 0 1 2 0 [0,1,2,3,4,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 8) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6832 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DN (SW 105 0 0 0 0 [0,5,2])))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6835 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 105 0 0 0 0 [0,5,2])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 7951 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6822 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 2280 0 1 2 0 [0,1,2,3,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6826 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 3683 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6826 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 3683 1 0 2 0 [3,4,5,0,2,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3762 0 2 1 0 [0,2,1,6,8,3,4])) (DN (SW 4972 0 1 2 0 [0,1,2,3,4,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6822 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 6825 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6825 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3762 0 2 1 0 [0,2,1,6,8,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl172_ok : checkNarSlice certNarTbl 7955 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6822 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 6826 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6826 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3762 0 2 1 0 [0,2,1,6,8,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6822 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 2280 0 1 2 0 [0,1,2,3,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6825 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 3683 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6825 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 3683 1 0 2 0 [3,4,5,0,2,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3762 0 2 1 0 [0,2,1,6,8,3,4])) (DN (SW 4972 0 1 2 0 [0,1,2,3,4,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl173_ok : checkNarSlice certNarTbl 7957 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 2708 0 2 1 0 [0,2,1,8,5,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6939 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3763 0 2 1 0 [0,2,1,6,8,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 30 0 0 0 0 [0,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6823 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 2708 0 1 2 0 [0,1,2,4,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2708 0 2 1 0 [0,2,1,8,5,4])) (DN (SW 2287 0 1 2 0 [0,1,2,4,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6939 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 3763 0 1 2 0 [0,1,2,3,4,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3763 0 2 1 0 [0,2,1,6,8,3,4])) (DN (SW 3766 0 1 2 0 [0,1,2,3,4,6,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl174_ok : checkNarSlice certNarTbl 7959 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6862 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1448 0 1 0 0 [0,6,2,1,7,4])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 105 0 0 0 0 [0,6,2]))) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1448 0 2 0 0 [0,3,1,2,4,7])) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 105 0 0 0 0 [0,3,1]))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6864 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 1057 0 2 0 0 [0,3,1,2,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1448 0 1 0 0 [0,6,2,1,7,4])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 6866 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 105 0 0 0 0 [0,2,1])) (DR 3)) (DL 3)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1081 1 0 0 0 [2,7,5,3,6])) (DF 5) (DF 5) (DF 5))
]
private theorem sl175_ok : checkNarSlice certNarTbl 7961 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (BS 2 (BP 2 (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6])) (DR 8)) (BP 2 (DN (SW 1413 0 1 0 0 [0,1,2,4,5,6])) (DR 8))) (DR 4))) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DR 4)) (BP 1 (DN (SW 687 0 1 0 0 [0,3,4,7])) (DR 4))) (DR 0))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 209 0 0 0 0 [4,0,4,1,2])) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 209 1 0 0 0 [0,2,0,4,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 1 0 2 0 [4,5,0,2,1,3,6,8,7])))) (DR 4))) (DR 0)) (DL 2))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 1496 2 1 0 0 [4,1,5,6,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 2 0 1 0 [7,8,0,3,1,2,4,6,5])))) (DR 4))) (DR 0)) (DL 2))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1826 2 1 0 0 [5,1,6,2,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 6478 1 0 2 0 [4,5,0,2,1,3,6,8,7])) (DR 6))) (DR 4))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 1542 2 1 0 0 [4,1,5,6,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 7964 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 1 0 2 0 [4,5,0,2,1,3,6,8,7])))) (DR 4))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 0) (DF 0) (SB (SW 1496 2 1 0 0 [4,1,5,6,0,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 6478 2 0 1 0 [7,8,0,3,1,2,4,6,5])))) (DR 4))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 1816 2 1 0 0 [5,1,6,2,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,4,7,6,1,2])))))) (DR 0)) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 199 1 0 0 0 [0,2,2,3])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 5470 1 2 0 0 [2,4,5,3,6,8,7,1]))) (DG 5 0))) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1))
]
private theorem sl177_ok : checkNarSlice certNarTbl 7968 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5635 1 2 0 0 [3,5,4,6,8,7,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DL 3)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4068 1 2 0 0 [3,5,4,8,7,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DL 3)) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DR 1)) (DG 4 0)) (DR 0)) (DL 2)))) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4282 1 2 0 0 [3,5,6,4,7,8,2])))) (DG 1 1)) (DL 3)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [0,2,4])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4284 1 0 2 0 [3,5,4,2,6,8,7])))) (DG 1 1)) (DL 3)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [0,2,4])) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3127 1 2 0 0 [2,4,5,3,6,1])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5620 1 2 0 0 [2,4,5,3,6,8,7,1])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DL 2)) (DR 0)))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 84 1 0 0 0 [0,1,3])) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl178_ok : checkNarSlice certNarTbl 7972 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 6 0) (DG 6 0)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 1428 0 1 0 0 [0,1,2,4,5,6])) (DN (SW 1428 0 1 0 0 [0,1,2,4,5,6])))) (BS 2 (DG 3 0) (DG 7 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1428 0 2 0 0 [0,1,3,5,6,8])) (DG 7 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1428 0 2 0 0 [0,1,3,5,6,8])) (DG 7 0)) (DG 3 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 4143 2 0 1 0 [5,6,7,1,2,3,4])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 4487 2 0 1 0 [5,8,6,7,1,2,4])) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 810 2 0 0 0 [5,8,6,0,1])) (DR 5)) (DL 5)) (BS 2 (BP 2 (DN (SW 408 2 1 0 0 [5,7,4])) (DR 5)) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [5,6,1])) (DR 5)) (DL 5)) (BS 2 (BP 2 (DN (SW 408 2 0 0 0 [5,6,1])) (DR 5)) (DL 5))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl179_ok : checkNarSlice certNarTbl 7976 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6469 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 6476 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DN (SW 1199 2 1 0 0 [1,1,5,6,0,3])) (DG 5 0)) (DL 1))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DN (SW 1162 1 0 0 0 [3,7,5,4,6,2]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 2 1 0 [0,2,1,7,8,3,5])) (DN (SW 6505 2 0 1 0 [6,7,8,0,2,1,5,3,4]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6505 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DN (SW 8112 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 1685 0 2 0 0 [0,3,1,2,5,4,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl180_ok : checkNarSlice certNarTbl 7980 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6505 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6505 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8112 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1439 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1893 0 1 0 0 [6,6,2,1,7,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1893 1 0 0 0 [7,7,5,4,6,6,1,2])) (DN (SW 1674 0 1 0 0 [0,6,2,1,7,4,5]))) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2187 2 1 0 0 [6,8,7,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl181_ok : checkNarSlice certNarTbl 7982 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7752 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6312 1 2 0 0 [3,5,6,4,7,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [3,7,6])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [3,7,6])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [4,5,3,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 931 0 2 0 0 [3,2,4,5,6])) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7753 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6348 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [4,6,3,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 931 0 2 0 0 [3,2,4,6,7])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [3,7,5])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [3,7,5])) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl182_ok : checkNarSlice certNarTbl 7984 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 4 1)) (BP 2 (DN (SW 4143 2 0 1 0 [5,6,7,1,2,3,4])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 4487 2 0 1 0 [5,8,6,7,1,2,4])) (DG 4 1))))) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 4 1)) (BP 2 (DN (SW 4143 2 0 1 0 [5,6,7,1,2,3,4])) (DG 4 1))) (BS 2 (DG 4 0) (BP 2 (DN (SW 4487 2 0 1 0 [5,8,6,7,1,2,4])) (DG 4 1))))) (BS 1 (DG 2 0) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 6 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 1428 0 1 0 0 [0,1,2,4,5,6]))) (BP 2 (DG 3 1) (DN (SW 1428 0 1 0 0 [0,1,2,4,5,6]))))))))) (SB (SW 1928 0 1 0 0 [0,3,1,2,4,5,7,6])) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8)) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 4143 0 1 2 0 [0,2,3,5,6,7,8]))))))))) (DF 7) (DF 7) (DF 3) (DF 3) (DF 7) (DF 7) (DF 7) (DF 3)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl183_ok : checkNarSlice certNarTbl 7986 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4186 0 2 1 0 [0,3,6,8,7,4,5])) (DG 3 1))) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3313 0 1 2 0 [1,2,3,4,5,8])) (DG 8 0))) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 201 2 0 0 0 [1,1,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 4785 2 0 1 0 [6,7,8,0,2,1,5,4]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,7,8,4,5]))) (DG 2 0))))))) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (SB (SW 42 1 0 0 0 [2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (BP 2 (DG 8 0) (DN (SW 3463 0 1 2 0 [1,2,3,5,6,7]))))))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7916 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 2 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1807 2 1 0 0 [1,6,5,0,4,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 7990 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 7917 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 0 0 0 0 [0,7])) (DF 3) (DF 3) (DF 3)) (SB (SW 2 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 734 2 1 0 0 [1,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 5544 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 2 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 0 0 0 0 [0,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 1085 1 2 0 0 [0,3,1,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 714 2 0 0 0 [5,8,6,0]))) (DG 4 0)) (DG 3 0)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (DG 2 0))))) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 91 2 0 0 0 [4,3,6])) (DF 2) (DF 2) (DF 3)) (SB (SW 905 1 2 0 0 [0,1,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 163 0 0 0 0 [0,5,1])) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5))
]
private theorem sl185_ok : checkNarSlice certNarTbl 7994 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 714 0 1 0 0 [0,1,2,4]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 91 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 247 0 2 0 0 [0,2,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 163 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 6 1) (BP 2 (DN (SW 999 0 1 0 0 [0,0,1,2,3])) (DG 8 0))) (DR 3)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DR 3)))))) (SB (SW 169 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (SB (SW 49 1 0 0 0 [3,5])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 8) (DF 5)) (DF 2) (SB (SW 858 0 2 0 0 [0,2,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 7934 2 0 1 0 [5,8,6,7,0,1,2,3,4]))) (DG 6 1))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 1462 2 0 0 0 [3,6,5,4,0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 2 0 0 0 0 [0,5])) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5))
]
private theorem sl186_ok : checkNarSlice certNarTbl 7997 sl186 = true := rfl

theorem nar_part15_ok : ∀ i, 7500 ≤ i → i < 8000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 7686
  · 
    by_cases h1 : i < 7587
    · 
      by_cases h2 : i < 7529
      · 
        by_cases h3 : i < 7516
        · 
          by_cases h4 : i < 7509
          · 
            by_cases h5 : i < 7505
            · 
              by_cases h6 : i < 7502
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 7502; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 7505; omega)
            · 
              by_cases h7 : i < 7506
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 7506; omega)
              · 
                by_cases h8 : i < 7507
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 7507; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 7509; omega)
          · 
            by_cases h9 : i < 7512
            · 
              by_cases h10 : i < 7510
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 7510; omega)
              · 
                by_cases h11 : i < 7511
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 7511; omega)
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 7512; omega)
            · 
              by_cases h12 : i < 7513
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 7513; omega)
              · 
                by_cases h13 : i < 7514
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 7514; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 7516; omega)
        · 
          by_cases h14 : i < 7523
          · 
            by_cases h15 : i < 7519
            · 
              by_cases h16 : i < 7517
              · exact (by omega : 7516 = i) ▸ st_7516_ok
              · 
                by_cases h17 : i < 7518
                · exact (by omega : 7517 = i) ▸ st_7517_ok
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 7519; omega)
            · 
              by_cases h18 : i < 7520
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 7520; omega)
              · 
                by_cases h19 : i < 7521
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 7521; omega)
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 7523; omega)
          · 
            by_cases h20 : i < 7526
            · 
              by_cases h21 : i < 7524
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 7524; omega)
              · 
                by_cases h22 : i < 7525
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 7525; omega)
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 7526; omega)
            · 
              by_cases h23 : i < 7527
              · exact (by omega : 7526 = i) ▸ st_7526_ok
              · 
                by_cases h24 : i < 7528
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 7528; omega)
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 7529; omega)
      · 
        by_cases h25 : i < 7550
        · 
          by_cases h26 : i < 7539
          · 
            by_cases h27 : i < 7532
            · 
              by_cases h28 : i < 7530
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 7530; omega)
              · 
                by_cases h29 : i < 7531
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 7531; omega)
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 7532; omega)
            · 
              by_cases h30 : i < 7534
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 7534; omega)
              · 
                by_cases h31 : i < 7536
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 7536; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 7539; omega)
          · 
            by_cases h32 : i < 7545
            · 
              by_cases h33 : i < 7542
              · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 7542; omega)
              · 
                by_cases h34 : i < 7543
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 7543; omega)
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 7545; omega)
            · 
              by_cases h35 : i < 7547
              · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 7547; omega)
              · 
                by_cases h36 : i < 7549
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 7549; omega)
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 7550; omega)
        · 
          by_cases h37 : i < 7567
          · 
            by_cases h38 : i < 7561
            · 
              by_cases h39 : i < 7554
              · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 7554; omega)
              · 
                by_cases h40 : i < 7558
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 7558; omega)
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 7561; omega)
            · 
              by_cases h41 : i < 7564
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 7564; omega)
              · 
                by_cases h42 : i < 7565
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 7565; omega)
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 7567; omega)
          · 
            by_cases h43 : i < 7577
            · 
              by_cases h44 : i < 7570
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 7570; omega)
              · 
                by_cases h45 : i < 7573
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 7573; omega)
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 7577; omega)
            · 
              by_cases h46 : i < 7580
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 7580; omega)
              · 
                by_cases h47 : i < 7583
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 7583; omega)
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 7587; omega)
    · 
      by_cases h48 : i < 7630
      · 
        by_cases h49 : i < 7615
        · 
          by_cases h50 : i < 7600
          · 
            by_cases h51 : i < 7594
            · 
              by_cases h52 : i < 7590
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 7590; omega)
              · 
                by_cases h53 : i < 7593
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 7593; omega)
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 7594; omega)
            · 
              by_cases h54 : i < 7596
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 7596; omega)
              · 
                by_cases h55 : i < 7598
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 7598; omega)
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 7600; omega)
          · 
            by_cases h56 : i < 7607
            · 
              by_cases h57 : i < 7602
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 7602; omega)
              · 
                by_cases h58 : i < 7604
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 7604; omega)
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 7607; omega)
            · 
              by_cases h59 : i < 7609
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 7609; omega)
              · 
                by_cases h60 : i < 7612
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 7612; omega)
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 7615; omega)
        · 
          by_cases h61 : i < 7624
          · 
            by_cases h62 : i < 7620
            · 
              by_cases h63 : i < 7618
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 7618; omega)
              · 
                by_cases h64 : i < 7619
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 7619; omega)
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 7620; omega)
            · 
              by_cases h65 : i < 7621
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 7621; omega)
              · 
                by_cases h66 : i < 7622
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 7622; omega)
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 7624; omega)
          · 
            by_cases h67 : i < 7627
            · 
              by_cases h68 : i < 7625
              · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 7625; omega)
              · 
                by_cases h69 : i < 7626
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 7626; omega)
                · exact (by omega : 7626 = i) ▸ st_7626_ok
            · 
              by_cases h70 : i < 7628
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 7628; omega)
              · 
                by_cases h71 : i < 7629
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 7629; omega)
                · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 7630; omega)
      · 
        by_cases h72 : i < 7662
        · 
          by_cases h73 : i < 7644
          · 
            by_cases h74 : i < 7636
            · 
              by_cases h75 : i < 7632
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 7632; omega)
              · 
                by_cases h76 : i < 7634
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 7634; omega)
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 7636; omega)
            · 
              by_cases h77 : i < 7639
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 7639; omega)
              · 
                by_cases h78 : i < 7642
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 7642; omega)
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 7644; omega)
          · 
            by_cases h79 : i < 7651
            · 
              by_cases h80 : i < 7645
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 7645; omega)
              · 
                by_cases h81 : i < 7648
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 7648; omega)
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 7651; omega)
            · 
              by_cases h82 : i < 7654
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 7654; omega)
              · 
                by_cases h83 : i < 7658
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 7658; omega)
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 7662; omega)
        · 
          by_cases h84 : i < 7675
          · 
            by_cases h85 : i < 7672
            · 
              by_cases h86 : i < 7665
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 7665; omega)
              · 
                by_cases h87 : i < 7670
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 7670; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 7672; omega)
            · 
              by_cases h88 : i < 7673
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 7673; omega)
              · 
                by_cases h89 : i < 7674
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 7674; omega)
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 7675; omega)
          · 
            by_cases h90 : i < 7680
            · 
              by_cases h91 : i < 7676
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 7676; omega)
              · 
                by_cases h92 : i < 7678
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 7678; omega)
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 7680; omega)
            · 
              by_cases h93 : i < 7681
              · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 7681; omega)
              · 
                by_cases h94 : i < 7683
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 7683; omega)
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 7686; omega)
  · 
    by_cases h95 : i < 7835
    · 
      by_cases h96 : i < 7753
      · 
        by_cases h97 : i < 7720
        · 
          by_cases h98 : i < 7703
          · 
            by_cases h99 : i < 7695
            · 
              by_cases h100 : i < 7689
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 7689; omega)
              · 
                by_cases h101 : i < 7692
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 7692; omega)
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 7695; omega)
            · 
              by_cases h102 : i < 7698
              · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 7698; omega)
              · 
                by_cases h103 : i < 7699
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 7699; omega)
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 7703; omega)
          · 
            by_cases h104 : i < 7712
            · 
              by_cases h105 : i < 7707
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 7707; omega)
              · 
                by_cases h106 : i < 7711
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 7711; omega)
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 7712; omega)
            · 
              by_cases h107 : i < 7715
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 7715; omega)
              · 
                by_cases h108 : i < 7718
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 7718; omega)
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 7720; omega)
        · 
          by_cases h109 : i < 7735
          · 
            by_cases h110 : i < 7726
            · 
              by_cases h111 : i < 7722
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 7722; omega)
              · 
                by_cases h112 : i < 7724
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 7724; omega)
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 7726; omega)
            · 
              by_cases h113 : i < 7728
              · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 7728; omega)
              · 
                by_cases h114 : i < 7731
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 7731; omega)
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 7735; omega)
          · 
            by_cases h115 : i < 7746
            · 
              by_cases h116 : i < 7740
              · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 7740; omega)
              · 
                by_cases h117 : i < 7744
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 7744; omega)
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 7746; omega)
            · 
              by_cases h118 : i < 7748
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 7748; omega)
              · 
                by_cases h119 : i < 7750
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 7750; omega)
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 7753; omega)
      · 
        by_cases h120 : i < 7794
        · 
          by_cases h121 : i < 7770
          · 
            by_cases h122 : i < 7762
            · 
              by_cases h123 : i < 7756
              · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 7756; omega)
              · 
                by_cases h124 : i < 7759
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 7759; omega)
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 7762; omega)
            · 
              by_cases h125 : i < 7765
              · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 7765; omega)
              · 
                by_cases h126 : i < 7767
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 7767; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 7770; omega)
          · 
            by_cases h127 : i < 7780
            · 
              by_cases h128 : i < 7773
              · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 7773; omega)
              · 
                by_cases h129 : i < 7776
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 7776; omega)
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 7780; omega)
            · 
              by_cases h130 : i < 7785
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 7785; omega)
              · 
                by_cases h131 : i < 7790
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 7790; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 7794; omega)
        · 
          by_cases h132 : i < 7815
          · 
            by_cases h133 : i < 7805
            · 
              by_cases h134 : i < 7798
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 7798; omega)
              · 
                by_cases h135 : i < 7802
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 7802; omega)
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 7805; omega)
            · 
              by_cases h136 : i < 7808
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 7808; omega)
              · 
                by_cases h137 : i < 7811
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 7811; omega)
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 7815; omega)
          · 
            by_cases h138 : i < 7826
            · 
              by_cases h139 : i < 7819
              · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 7819; omega)
              · 
                by_cases h140 : i < 7823
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 7823; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 7826; omega)
            · 
              by_cases h141 : i < 7829
              · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 7829; omega)
              · 
                by_cases h142 : i < 7832
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 7832; omega)
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 7835; omega)
    · 
      by_cases h143 : i < 7927
      · 
        by_cases h144 : i < 7878
        · 
          by_cases h145 : i < 7858
          · 
            by_cases h146 : i < 7847
            · 
              by_cases h147 : i < 7839
              · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 7839; omega)
              · 
                by_cases h148 : i < 7843
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 7843; omega)
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 7847; omega)
            · 
              by_cases h149 : i < 7851
              · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 7851; omega)
              · 
                by_cases h150 : i < 7855
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 7855; omega)
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 7858; omega)
          · 
            by_cases h151 : i < 7868
            · 
              by_cases h152 : i < 7861
              · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 7861; omega)
              · 
                by_cases h153 : i < 7865
                · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 7865; omega)
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 7868; omega)
            · 
              by_cases h154 : i < 7871
              · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 7871; omega)
              · 
                by_cases h155 : i < 7874
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 7874; omega)
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 7878; omega)
        · 
          by_cases h156 : i < 7906
          · 
            by_cases h157 : i < 7892
            · 
              by_cases h158 : i < 7882
              · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 7882; omega)
              · 
                by_cases h159 : i < 7887
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 7887; omega)
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 7892; omega)
            · 
              by_cases h160 : i < 7897
              · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 7897; omega)
              · 
                by_cases h161 : i < 7902
                · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 7902; omega)
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 7906; omega)
          · 
            by_cases h162 : i < 7918
            · 
              by_cases h163 : i < 7911
              · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 7911; omega)
              · 
                by_cases h164 : i < 7916
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 7916; omega)
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 7918; omega)
            · 
              by_cases h165 : i < 7921
              · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 7921; omega)
              · 
                by_cases h166 : i < 7924
                · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 7924; omega)
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 7927; omega)
      · 
        by_cases h167 : i < 7961
        · 
          by_cases h168 : i < 7944
          · 
            by_cases h169 : i < 7935
            · 
              by_cases h170 : i < 7930
              · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 7930; omega)
              · 
                by_cases h171 : i < 7933
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 7933; omega)
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 7935; omega)
            · 
              by_cases h172 : i < 7937
              · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 7937; omega)
              · 
                by_cases h173 : i < 7941
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 7941; omega)
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 7944; omega)
          · 
            by_cases h174 : i < 7955
            · 
              by_cases h175 : i < 7947
              · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 7947; omega)
              · 
                by_cases h176 : i < 7951
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 7951; omega)
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 7955; omega)
            · 
              by_cases h177 : i < 7957
              · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 7957; omega)
              · 
                by_cases h178 : i < 7959
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 7959; omega)
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 7961; omega)
        · 
          by_cases h179 : i < 7982
          · 
            by_cases h180 : i < 7972
            · 
              by_cases h181 : i < 7964
              · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 7964; omega)
              · 
                by_cases h182 : i < 7968
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 7968; omega)
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 7972; omega)
            · 
              by_cases h183 : i < 7976
              · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 7976; omega)
              · 
                by_cases h184 : i < 7980
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 7980; omega)
                · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 7982; omega)
          · 
            by_cases h185 : i < 7990
            · 
              by_cases h186 : i < 7984
              · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 7984; omega)
              · 
                by_cases h187 : i < 7986
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 7986; omega)
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 7990; omega)
            · 
              by_cases h188 : i < 7994
              · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 7994; omega)
              · 
                by_cases h189 : i < 7997
                · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 7997; omega)
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 8000; omega)

end NarP15

end XYXAvoid
