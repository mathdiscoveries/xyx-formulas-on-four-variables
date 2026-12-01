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
# Shared Narayana Library Verification Part 31 (states 14249..14671)
-/

@[expose] public section

namespace XYXAvoid

section NarP31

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
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 12091 0 1 2 3 [0,1,2,3,4,5,6,7])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 7) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13633 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 9600 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9545 1 0 2 0 [5,3,4,0,2,1,7,6,8]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1775 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1906 1 0 0 0 [7,7,4,3,6,6,0,1]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1271 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1777 0 2 0 0 [3,3,0,1,4,6,7]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1466 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl0_ok : checkNarSlice certNarTbl 14249 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13637 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 1772 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1)) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1585 2 3 0 0 [3,5,6,4,8,7])))
]
private theorem sl1_ok : checkNarSlice certNarTbl 14251 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13640 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 1777 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1744 0 2 0 0 [6,6,2,1,8,3,5]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1777 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1744 0 3 0 0 [3,3,1,2,5,6,8]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 3))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 9483 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 9607 2 0 3 0 [4,3,5,1,0,2,8,6,7]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1474 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (DF 1))
]
private theorem sl2_ok : checkNarSlice certNarTbl 14252 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13654 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 1775 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1906 1 0 0 0 [5,5,3,2,4,4,0,1])) (DG 8 0)) (DL 6))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 6) (DF 6) (DF 8) (SB (SW 5393 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 6)) (SB (SW 1271 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1777 0 2 0 0 [2,2,0,1,3,4,5]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl3_ok : checkNarSlice certNarTbl 14253 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13655 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 1775 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1906 1 0 0 0 [5,5,3,2,4,4,0,1]))) (DG 6 1))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5393 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (SB (SW 5393 0 1 2 0 [6,0,1,7,2,3,4,5]))) (SB (SW 1271 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1777 0 2 0 0 [2,2,0,1,3,4,5]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13650 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 1906 1 0 0 0 [5,5,3,2,4,4,0,1]))))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 7)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1))
]
private theorem sl4_ok : checkNarSlice certNarTbl 14254 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13656 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 1775 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1906 1 0 0 0 [5,5,3,2,4,4,0,1]))) (DL 6))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5393 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (SB (SW 5393 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1271 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1777 0 2 0 0 [2,2,0,1,3,4,5]))) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13672 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 613 1 0 0 0 [5,5,2,4]))) (DG 6 1))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (SB (SW 5089 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 8)) (SB (SW 574 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 724 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 1))
]
private theorem sl5_ok : checkNarSlice certNarTbl 14256 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13673 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DG 8 0)))) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 6) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13715 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17974 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16113 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 3 0)) (DG 4 0)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 461 2 1 0 0 [4,5,1])) (DF 0) (DF 4) (DF 0) (SB (SW 3311 2 3 1 0 [4,6,5,7,2,1])) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 6757 0 2 3 0 [1,0,2,4,5,6,3,7,8])) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 2174 0 2 3 0 [1,2,6,8])) (DF 0) (DF 2))
]
private theorem sl6_ok : checkNarSlice certNarTbl 14258 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 13711 0 1 3 2 [0,1,3,2,7,8,4,5,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15891 1 3 0 2 [3,1,2,8,7,0,5,6,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 484 1 3 0 0 [1,3,7])) (DF 0) (DF 4) (DF 0) (SB (SW 4589 2 1 3 0 [4,5,6,2,1,3,7])) (DF 0) (DF 0) (DF 4)) (SB (SW 4879 0 1 2 0 [7,0,8,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (SB (SW 1074 1 3 0 0 [5,2,3,6,8])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 405 1 3 0 0 [5,3,6]))) (SB (SW 589 3 2 0 0 [3,8,2,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 3) (DF 0) (DF 2))
]
private theorem sl7_ok : checkNarSlice certNarTbl 14260 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 13710 0 1 3 2 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15889 1 3 2 0 [3,2,1,7,8,6,5,4,0]))) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (SB (SW 4733 0 1 3 0 [4,0,5,1,2,3,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (DG 0 0)) (DR 4)))))) (SB (SW 484 1 3 0 0 [1,3,6])) (DF 0) (DF 4) (DF 0) (SB (SW 5617 1 2 3 0 [0,1,2,3,5,4,8,6])) (DF 0) (DF 0) (DF 4)) (SB (SW 589 1 2 0 0 [7,3,8,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 4267 3 0 2 0 [3,7,6,8,0,4,5])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 3) (DF 0) (DF 2))
]
private theorem sl8_ok : checkNarSlice certNarTbl 14261 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13714 0 1 3 2 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17071 1 3 0 2 [3,1,2,8,7,0,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2701 0 1 2 0 [7,0,8,2,4,6])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2791 0 1 2 0 [7,0,8,2,4,6])) (DG 2 1)) (DG 2 0))) (DL 8))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (SB (SW 461 2 1 0 0 [4,5,1])) (DF 0) (DF 4) (DF 0) (SB (SW 722 1 3 0 0 [0,1,3,7])) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 607 3 2 0 0 [3,8,2,6])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 3) (DF 0) (DF 2))
]
private theorem sl9_ok : checkNarSlice certNarTbl 14262 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13713 0 1 3 2 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17068 1 3 2 0 [3,2,1,7,8,6,5,4,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 6778 0 1 2 0 [6,0,7,1,3,2,8,4,5])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 6925 2 1 0 0 [8,5,4,7,2,3,1,6,0])) (DG 2 1)) (DG 2 0))) (DL 7))) (DL 6)))) (DF 3) (DF 3) (DF 3)) (SB (SW 461 2 1 0 0 [4,5,1])) (DF 0) (DF 4) (DF 0) (SB (SW 722 1 3 0 0 [0,1,3,6])) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 597 3 2 0 0 [3,7,8,2])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 3) (DF 0) (DF 2))
]
private theorem sl10_ok : checkNarSlice certNarTbl 14263 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 13707 0 1 3 2 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 15696 1 2 3 0 [2,3,1,5,6,4,8,7,0]))) (DG 3 0))) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 6803 0 1 2 0 [7,0,8,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8364 0 1 2 0 [7,0,8,1,3,2,4,5,6]))) (DG 2 0))) (DG 0 0)) (DR 7)) (DL 7))))) (SB (SW 6802 0 1 3 0 [4,0,5,1,2,3,6,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 8259 1 0 3 0 [5,2,1,3,4,0,6,8,7]))) (DG 3 0))) (DG 0 0)) (DR 4)) (DL 4))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)))) (SB (SW 6758 0 2 3 0 [1,0,2,4,5,6,3,7,8])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DR 3) (DN (SW 8260 2 0 3 0 [2,5,4,6,1,0,3,7,8]))) (DL 3))) (DL 2)) (DG 0 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)))) (SB (SW 484 1 2 0 0 [1,2,4])) (DF 0) (SB (SW 7335 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DF 0) (SB (SW 8016 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DF 0) (DF 0) (SB (SW 9088 1 2 3 0 [0,1,2,3,5,4,6,8,7])))
]
private theorem sl11_ok : checkNarSlice certNarTbl 14264 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 13708 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15801 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6776 0 1 2 0 [7,0,8,1,3,2,4,5,6]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6929 0 1 2 0 [7,0,8,1,3,2,4,5,6]))) (DG 2 0))) (DL 8))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (SB (SW 484 1 2 0 0 [1,2,4])) (DF 0) (DF 7) (DF 0) (SB (SW 722 1 3 0 0 [0,1,3,7])) (DF 0) (DF 0) (DF 7)) (SB (SW 3658 0 1 3 0 [4,0,5,2,3,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 722 2 3 0 0 [2,5,6,8])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 3))
]
private theorem sl12_ok : checkNarSlice certNarTbl 14265 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 13709 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15805 1 2 3 0 [2,3,1,5,4,7,8,6,0])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6775 0 1 2 0 [6,0,7,1,3,2,8,4,5]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 6928 0 1 2 0 [6,0,7,1,3,2,8,4,5]))) (DG 2 0))) (DL 7))) (DL 6)))) (DF 3) (DF 3) (DF 3)) (SB (SW 484 1 2 0 0 [1,2,4])) (DF 0) (DF 6) (DF 0) (SB (SW 722 1 3 0 0 [0,1,3,6])) (DF 0) (DF 0) (DF 6)) (SB (SW 722 1 3 0 0 [5,2,3,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 3703 0 3 2 0 [1,3,6,7,8,2,5])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 3))
]
private theorem sl13_ok : checkNarSlice certNarTbl 14266 sl13 = true := rfl

private def st_14267 : NState := [(NF [0,1,0] [[],[1]] [] [] 7 7),(NF [1,0,1] [[1],[]] [] [] 7 7),(NF [1,2,1] [[1],[2]] [] [] 7 7),(NF [1,3,1] [[1],[2]] [] [] 7 7),(NF [2,0,2] [[2],[]] [] [] 7 7),(NF [2,1,2] [[2],[1]] [] [] 7 7),(NF [2,3,2] [[2],[2]] [] [] 7 7),(NF [3,0,3] [[2],[]] [] [] 7 7),(NF [3,1,3] [[2],[1]] [] [] 7 7)]
private def t1 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13712 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17048 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3651 0 1 2 0 [7,0,8,1,2,4,6])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2421 1 2 0 0 [8,2,1,6,4])) (DG 2 1)) (DG 2 0))) (DL 8))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 6777 0 1 3 0 [4,0,5,1,2,3,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 6930 0 1 3 0 [4,0,5,1,2,3,6,7,8])) (DG 3 1)) (DG 3 0))) (DL 5))) (DL 4))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (SB (SW 688 2 3 0 0 [2,5,6,8])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6458 0 3 2 0 [1,0,3,7,8,2,4,6,5])) (DR 3)) (DL 3)) (DR 2)) (DL 2)) (DG 0 0)) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 80 0 0 0 0 [1,6,0])) (DR 2)) (DL 2)) (DG 0 0)) (DL 1)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 3 (D (BS 0 (BP 0 (BS 3 (BP 3 (DN (SW 163 3 0 0 0 [2,4,6])) (DR 2)) (DL 2)) (DG 0 0)) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 2) (DF 0) (DF 2))
private theorem t1_ok : checkNarTree certNarTbl st_14267 1 t1 = true := rfl
private def t0 : NarTree := FR 0 t1 (SB (SW 227 1 2 0 0 [0,1,2])) (DF 0) (DF 4) (DF 0) (SB (SW 722 1 2 0 0 [0,1,2,4])) (DF 0) (DF 0) (DF 4)
private theorem t0_ok : checkNarTree certNarTbl st_14267 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_14267_ok : ∃ st tr, certNarTbl.get 14267 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14267) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13717 0 1 3 2 [0,2,1,3,5,4,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15704 1 2 3 0 [4,5,3,7,8,6,0,1,2]))) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 4611 0 1 2 0 [2,0,1,3,5,4,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13718 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15819 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 9528 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 2)) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 14268 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13719 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15821 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 3327 0 1 3 0 [1,0,2,4,5,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1390 3 0 0 0 [5,7,6,3,2,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 3 0 0 [0,0,5,2,6])) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 14270 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13723 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13731 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15928 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DN (SW 12247 1 2 0 3 [4,3,5,7,6,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (SB (SW 4611 0 1 2 0 [2,0,1,3,5,4,8])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 9528 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2)) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 14271 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13722 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13732 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 13732 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DN (SW 12248 1 2 0 3 [4,3,5,0,1,2,7,6]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 6242 0 1 3 0 [1,0,2,3,4,5,7,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1769 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2)) (SB (SW 1513 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 14272 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 13724 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13733 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 13755 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 16012 1 2 3 0 [3,4,5,6,7,8,0,1,2]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 0) (SB (SW 7157 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7536 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0)) (DF 2) (SB (SW 1465 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1770 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2)) (SB (SW 1769 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 14273 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13731 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12247 1 2 0 3 [4,3,5,7,6,0,1,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9463 1 2 0 0 [5,4,3,7,8,6,0,1,2]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 472 1 0 0 0 [5,3,2]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0)))))))) (DF 2)) (SB (SW 3130 1 0 3 0 [7,4,3,5,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3130 2 0 3 0 [4,7,6,8,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 14274 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13732 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12248 1 2 0 3 [4,3,5,0,1,2,7,6])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1753 1 0 0 0 [7,7,5,3,6,0,2]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 472 1 0 0 0 [5,3,2]))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0)))))))) (DF 2)) (SB (SW 3313 3 1 0 0 [8,7,6,5,4,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1515 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,5,6])) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 14275 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 13733 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16012 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [7,4,3,8,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [7,4,3,8,6]))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0)))))))) (DF 2)) (DF 0) (SB (SW 3812 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4039 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0)) (SB (SW 954 1 3 0 0 [5,5,3,4,7])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 954 2 3 0 0 [3,3,5,6,8])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 14276 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13726 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15942 1 2 3 0 [4,5,3,7,8,6,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13725 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15944 1 2 3 0 [4,5,3,7,8,6,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 8) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 14277 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13727 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15980 1 2 3 0 [3,4,5,6,7,8,0,1,2]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 0) (SB (SW 7067 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7538 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13728 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15996 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (SB (SW 9528 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 14279 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13729 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15998 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 8) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [3,5,7,6])) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 13730 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16003 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 0) (SB (SW 4068 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4068 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0)) (DF 2) (SB (SW 1770 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 14281 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13734 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13743 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 9592 1 2 0 0 [5,4,3,7,8,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13735 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13744 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 3328 0 1 3 0 [1,0,2,4,6,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1336 1 0 0 0 [7,7,5,3,6,0])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2343 3 0 2 0 [5,6,3,0,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 3 1 0 0 [2,6,7,0,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 14283 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13736 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13745 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 0) (SB (SW 5099 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1074 1 2 0 0 [7,4,3,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 3 1 0 0 [6,8,7,5,5,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1747 3 2 0 0 [4,7,8,3,3,6,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13743 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 14285 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13744 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (SB (SW 3316 3 1 0 0 [8,7,6,4,2,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 744 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1071 3 1 0 0 [2,6,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13745 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 0) (SB (SW 3803 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1071 3 1 0 0 [6,8,5,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1071 3 2 0 0 [4,7,3,6,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 14287 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13738 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9546 1 2 0 0 [5,4,3,7,8,6,0,1,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2505 0 1 3 0 [6,1,0,2,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2505 0 2 3 0 [3,0,1,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13737 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1730 1 0 0 0 [7,7,5,3,6,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2569 0 1 3 0 [1,0,2,4,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,6])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 14289 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13739 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 5034 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1466 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1466 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13740 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3141 1 0 3 0 [7,3,5,6,1,2])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3141 2 0 3 0 [4,6,8,3,0,2])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 723 1 3 0 0 [0,3,5,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 14291 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13741 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3329 0 1 3 0 [1,0,2,3,4,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 746 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13742 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 3856 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 724 1 3 0 0 [5,3,4,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 724 2 3 0 0 [3,5,6,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 14293 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13746 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13748 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 7157 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13747 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16011 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DG 7 1))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 6) (DF 6) (SB (SW 7157 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 14295 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DN (SW 13755 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 16012 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7157 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13748 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 14297 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13749 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 15705 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DG 7 1))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (SB (SW 7157 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13750 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16008 1 2 0 3 [3,2,5,4,0,1,7,8,6]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 14299 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13751 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 6) (DF 6) (DF 6) (SB (SW 7157 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13752 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16009 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DG 7 1))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 7536 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl34_ok : checkNarSlice certNarTbl 14301 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DN (SW 13753 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 16010 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 6) (SB (SW 7536 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1770 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13754 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7536 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6)) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1769 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1465 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 14303 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13756 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17058 1 3 2 0 [5,4,3,7,8,6,0,2,1])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 1390 3 0 0 0 [5,7,6,3,2,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1336 3 0 0 0 [5,5,7,6,3,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9529 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 722 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 3 0 0 [0,0,5,2,6])) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 14305 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13762 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13774 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13774 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DN (SW 12409 1 2 0 3 [4,3,5,0,1,2,7,6])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9530 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1769 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2)) (SB (SW 1513 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (SB (SW 1862 0 3 0 0 [3,3,0,2,5,5,6])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 14306 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13766 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16305 3 1 2 0 [7,8,6,5,4,3,2,0,1])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9531 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13757 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18929 2 1 3 0 [4,5,3,8,7,6,1,0,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1))))))) (SB (SW 3330 0 2 3 0 [0,1,2,4,5,7])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9592 2 3 0 0 [4,5,3,8,7,6,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1759 2 0 0 0 [8,8,5,3,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1759 3 0 0 0 [5,5,8,6,3,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 688 2 3 0 0 [1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1483 2 3 0 0 [1,3,5,2,8,6])) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 14307 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13761 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13773 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17091 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DN (SW 17109 1 2 0 3 [4,3,5,7,6,8,0,1,2])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 1390 2 0 0 0 [4,7,6,3,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 1336 2 0 0 0 [4,4,7,6,3,1])) (DR 5))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 3327 0 1 2 0 [2,0,1,5,4,8])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 9529 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0))
]
private theorem sl39_ok : checkNarSlice certNarTbl 14309 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13763 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13775 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13778 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 17116 1 2 3 0 [3,4,5,6,7,8,0,1,2])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (SB (SW 1390 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 1336 2 3 0 0 [3,3,5,6,4,8])) (DR 4))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5101 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5407 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0)) (DF 2) (SB (SW 722 1 2 0 0 [7,4,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1766 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1))
]
private theorem sl40_ok : checkNarSlice certNarTbl 14310 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13764 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13776 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13776 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DN (SW 12616 2 1 0 3 [4,3,5,1,0,2,8,6])))) (DG 1 1)) (DG 4 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1))))))) (SB (SW 4612 0 2 3 0 [0,1,2,3,4,8,7])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DN (SW 9594 2 0 3 0 [4,3,5,1,0,2,8,6,7])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1390 2 0 0 0 [8,5,3,6,1,2])) (DF 2) (DF 2) (DF 7) (DF 2) (SB (SW 1759 2 0 0 0 [8,8,5,3,6,1,2])) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1551 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1390 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1759 2 3 0 0 [1,1,3,5,2,8,6])) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 14311 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13773 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17109 1 2 0 3 [4,3,5,7,6,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 9464 1 2 0 0 [5,4,3,7,8,6,0,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1390 2 0 0 0 [4,7,6,3,1,0])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 14312 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13774 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12409 1 2 0 3 [4,3,5,0,1,2,7,6])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1753 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)))))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 786 3 1 0 0 [8,7,5,4])) (DF 1) (DF 1) (DF 1)) (SB (SW 1515 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,5,6])) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 14313 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13775 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17116 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [7,4,8,8,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 992 1 2 0 0 [7,4,8,8,5])) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)))))))) (DF 2)) (DF 0) (SB (SW 5073 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5309 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 373 1 3 0 0 [5,4,8])) (DF 1) (DF 1) (DF 1)) (SB (SW 924 2 3 0 0 [3,5,6,4,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl44_ok : checkNarSlice certNarTbl 14314 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13776 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12616 2 1 0 3 [4,3,5,1,0,2,8,6])) (DG 2 1))) (DG 1 1)) (DG 4 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1766 2 0 0 0 [8,8,5,3,6,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 792 2 0 0 0 [5,3,1,2])) (DG 1 1)) (DG 4 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1)))))))) (DF 2)) (SB (SW 4596 3 2 0 0 [7,8,6,5,4,1,0])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 718 3 1 0 0 [5,8,7,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 924 2 3 0 0 [1,3,5,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 718 3 1 0 0 [2,6,7,0])) (DF 0))
]
private theorem sl45_ok : checkNarSlice certNarTbl 14315 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13765 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17095 1 2 3 0 [4,5,3,7,8,6,0,1,2])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1390 2 0 0 0 [4,7,6,3,1,0])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13767 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16311 3 1 2 0 [7,8,4,3,6,5,2,0,1])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 0) (SB (SW 5103 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5294 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1754 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 14316 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 2 1) (DN (SW 13768 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16307 3 1 2 0 [7,8,6,5,4,3,2,0,1])))) (DG 1 1)) (DG 4 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1))))))) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1552 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3161 1 2 3 0 [0,1,3,5,7,8])) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13769 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17102 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (SB (SW 1390 2 0 0 0 [4,7,6,3,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 1336 2 0 0 0 [4,4,7,6,3,1])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 9529 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,4,1,6])) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 14318 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13770 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17104 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 740 0 3 0 0 [3,5,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,7,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [3,5,7,6])) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 14320 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13771 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17108 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 1337 2 3 0 0 [3,3,5,6,4,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5104 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5239 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0)) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1))
]
private theorem sl49_ok : checkNarSlice certNarTbl 14321 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13772 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18937 2 1 3 0 [4,5,3,8,7,6,1,0,2])) (DG 2 1))) (DG 1 1)) (DG 4 1))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1))))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 2 1)) (BP 3 (DN (SW 6268 2 0 3 0 [4,3,5,0,2,8,6,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1759 2 0 0 0 [8,8,5,3,6,1,2])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1553 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3162 1 2 3 0 [0,1,5,2,7,6])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13777 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17115 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DG 7 1)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1390 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,4])) (DF 0))
]
private theorem sl50_ok : checkNarSlice certNarTbl 14322 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13778 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17116 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 5101 1 2 0 0 [7,3,2,8,5,4,0,1])) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1390 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13779 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 15820 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DG 7 1)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (SB (SW 5101 1 2 0 0 [7,3,2,8,5,4,0,1])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1390 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,4])) (DF 0))
]
private theorem sl51_ok : checkNarSlice certNarTbl 14324 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13780 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16306 3 1 2 0 [7,8,6,3,2,5,4,0,1])))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,4])) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13781 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17113 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DG 7 1)) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (SB (SW 1390 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1336 2 0 0 0 [3,3,5,4,2,1])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 5407 1 2 0 0 [7,3,2,8,5,4,0,1])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 722 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,4])) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 14326 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13782 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17114 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0))) (DG 1 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0))))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 6 0)) (BP 3 (DN (SW 1336 2 0 0 0 [3,3,5,4,2,1])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 5407 1 2 0 0 [7,3,2,8,5,4,0,1])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 1 2 0 0 [0,0,3,1,4])) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 14328 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13808 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DN (SW 13817 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 5 0) (BP 3 (DN (SW 13816 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DN (SW 13883 0 1 3 2 [0,2,1,3,5,4,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13817 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DN (SW 18258 1 2 0 3 [4,3,5,0,1,2,7,8,6])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 13883 3 1 0 2 [7,6,8,5,3,4,2,0,1])) (DN (SW 18504 1 0 3 2 [3,5,4,0,2,1,7,6,8]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 3392 0 1 3 0 [0,2,3,5,6,7]))))))))))) (DF 1) (SB (SW 6242 0 1 3 0 [1,0,2,3,4,5,7,8])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 9530 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1)) (DF 2) (SB (SW 1769 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2)) (SB (SW 1513 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (SB (SW 1862 0 3 0 0 [3,3,0,2,5,5,6])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 14329 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13811 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13847 0 1 3 2 [0,2,1,3,5,4,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16379 3 1 2 0 [7,8,6,5,4,3,2,0,1])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16431 3 1 0 2 [7,6,8,5,3,4,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1)))))))))) (DF 1) (DF 8) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 9531 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 14330 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13809 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13818 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 4 0) (BP 3 (DN (SW 13818 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DN (SW 13884 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13840 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DN (SW 13890 2 1 3 0 [5,6,3,4,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 13890 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 18514 1 2 3 0 [3,4,5,6,7,8,0,1,2]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DN (SW 3392 2 1 3 0 [5,6,3,4,8,7]))))))))))) (DF 0) (SB (SW 7638 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7638 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0)) (DF 2) (SB (SW 1769 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (SB (SW 1766 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2)) (DF 1) (SB (SW 1769 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1766 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1)) (SB (SW 1513 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (SB (SW 1862 2 3 0 0 [3,3,5,6,4,4,8])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 14331 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13816 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 13883 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13883 2 1 0 3 [7,6,8,4,3,5,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18504 1 0 2 3 [3,4,5,0,1,2,7,6,8])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 3392 0 1 2 0 [0,1,3,4,6,7])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 9467 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DN (SW 472 1 2 0 0 [5,4,8]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DN (SW 472 1 0 0 0 [5,3,2]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 3392 0 1 2 0 [0,1,3,4,6,7])))))))))) (DF 2)) (DF 1) (SB (SW 3130 1 0 3 0 [7,4,3,5,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1)) (SB (SW 1513 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3130 1 2 3 0 [0,3,4,5,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 14332 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13817 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 13883 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18258 1 2 0 3 [4,3,5,0,1,2,7,8,6])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18504 1 0 3 2 [3,5,4,0,2,1,7,6,8])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 3392 0 1 3 0 [0,2,3,5,6,7])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 1753 1 0 0 0 [7,7,5,3,6,0,2])) (DN (SW 1753 1 0 0 0 [7,7,5,3,6,0,2]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DN (SW 472 1 0 0 0 [5,3,2]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DN (SW 774 0 1 0 0 [6,2,0,3])))))))))) (DF 2)) (DF 1) (SB (SW 3313 3 1 0 0 [8,7,6,5,4,1])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 786 3 1 0 0 [8,7,5,4])) (DF 1)) (SB (SW 1515 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 3 0 0 [0,0,3,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 3 0 0 [0,5,6])) (DF 0))
]
private theorem sl58_ok : checkNarSlice certNarTbl 14333 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13818 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 13884 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13890 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18514 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 3392 2 1 3 0 [5,6,3,4,8,7])) (DG 2 1)))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1753 1 2 0 0 [7,7,4,3,8,5,6])) (DN (SW 472 1 2 0 0 [4,3,6]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 1753 1 2 0 0 [7,7,4,3,8,5,6])) (DN (SW 472 1 2 0 0 [4,3,6]))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DN (SW 774 2 1 0 0 [8,6,5,3])))))))))) (DF 2)) (DF 0) (SB (SW 3813 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5411 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0)) (DF 1) (SB (SW 954 1 3 0 0 [5,5,3,4,7])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 373 1 3 0 0 [5,4,8])) (DF 1)) (SB (SW 1515 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 14334 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13810 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13848 0 1 3 2 [0,2,1,3,5,4,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 13848 2 1 3 0 [7,8,6,4,5,3,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12530 1 3 0 2 [5,3,4,0,2,1,7,6]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1)))))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1)) (SB (SW 1513 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 14335 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13812 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13849 0 1 3 2 [0,2,1,4,3,7,8,5,6]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 13870 2 1 3 0 [5,6,3,4,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16439 3 1 2 0 [7,8,4,3,6,5,2,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1)))))))))) (DF 0) (SB (SW 5035 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 7639 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1754 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl61_ok : checkNarSlice certNarTbl 14336 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13813 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 13875 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13875 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 12568 1 3 0 2 [5,3,4,0,2,1,7,6])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1)))))))))) (DF 2) (SB (SW 9530 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1)) (SB (SW 1513 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [3,3,0,1,4,4,6])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 14337 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 3 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13814 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 5 0) (BP 3 (DN (SW 13874 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18257 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18444 1 3 0 2 [5,3,4,7,6,8,0,2,1])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1)))))))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 740 0 3 0 0 [3,5,6,7])) (DG 2 1))) (DR 4))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 792 1 3 0 0 [4,5,7,8])) (DF 1)) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [3,5,7,6])) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 14338 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13815 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 4 0) (BP 3 (DN (SW 13876 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 13882 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 18455 1 3 2 0 [4,3,7,8,5,6,0,2,1])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1)))))))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 740 2 3 0 0 [3,4,8,7])) (DG 2 1))) (DR 3))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5412 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5412 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0)) (DF 2) (SB (SW 1766 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1))
]
private theorem sl64_ok : checkNarSlice certNarTbl 14339 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 13819 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13827 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (SB (SW 9594 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (SB (SW 721 3 0 0 0 [5,3,3,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 13807 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13828 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 1) (SB (SW 3328 0 1 3 0 [1,0,2,4,6,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (SB (SW 4800 1 0 2 0 [7,3,4,6,0,2,1,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 2860 3 0 2 0 [5,6,8,3,0,4])) (DF 0) (DF 0) (SB (SW 721 3 0 0 0 [5,3,3,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 3 1 0 0 [2,6,7,0,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl65_ok : checkNarSlice certNarTbl 14340 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13820 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13830 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 0) (SB (SW 5036 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1336 1 2 0 0 [7,7,4,3,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1747 3 1 0 0 [6,8,7,5,5,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (SB (SW 1421 3 2 0 0 [4,7,8,3,6,5])) (DF 0) (DF 0) (SB (SW 721 3 2 0 0 [4,3,3,6])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 13827 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 8 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1769 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 14342 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 13828 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 1) (SB (SW 3316 3 1 0 0 [8,7,6,4,2,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 744 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1071 3 1 0 0 [2,6,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 2590 0 2 3 0 [1,2,5,6,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 5 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 1) (SB (SW 3316 3 1 0 0 [8,7,6,4,2,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 5) (DF 1)) (SB (SW 744 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 5527 3 1 2 0 [2,6,7,0,3,4,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 14344 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13830 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 0) (SB (SW 3814 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1071 3 1 0 0 [6,8,5,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (SB (SW 744 2 3 0 0 [3,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13821 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 9550 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DG 8 0)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2505 0 1 3 0 [6,1,0,2,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2505 2 1 3 0 [1,6,7,8,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 14346 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13822 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 1730 1 0 0 0 [7,7,5,3,6,0,2])) (DR 8)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2569 0 1 3 0 [1,0,2,4,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,6])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13823 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1730 1 2 0 0 [7,7,4,3,8,5,6])) (DG 6 0)))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 3859 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (SB (SW 1466 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1)) (SB (SW 745 2 3 0 0 [3,5,6,8])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl69_ok : checkNarSlice certNarTbl 14348 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 13824 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 8 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 723 1 3 0 0 [7,4,5,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [3,3,0,1,4,4,6])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 723 1 3 0 0 [0,3,5,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 13825 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 746 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 214 0 3 0 0 [3,2])) (DG 2 1)) (DG 2 0)) (DR 4))) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 3329 0 1 3 0 [1,0,2,3,4,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl70_ok : checkNarSlice certNarTbl 14350 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13826 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (DG 2 0))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 746 2 3 0 0 [3,5,6,7])) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 214 2 3 0 0 [3,6])) (DG 2 1)) (DG 2 0)) (DR 3))) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5260 3 1 2 0 [2,7,8,0,4,3,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (SB (SW 724 1 3 0 0 [5,3,4,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 6) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 14352 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13832 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13841 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (BS 3 (DG 8 1) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (DL 6)) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (DL 6))))))))) (SB (SW 7159 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 14353 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13839 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (BS 3 (BP 3 (DN (SW 13889 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 13889 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1)) (BS 3 (BP 3 (DN (SW 18513 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)) (DG 7 1))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DN (SW 3392 0 1 2 0 [0,1,2,3,4,5])) (DG 6 0)) (DG 7 1))))))))) (DF 6) (DF 6) (SB (SW 7159 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 14354 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13840 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (BS 3 (DG 7 1) (BP 3 (DN (SW 13890 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 13890 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))) (BS 3 (DG 6 1) (BP 3 (DN (SW 18514 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 3392 0 1 2 0 [0,1,2,3,4,5])) (DG 6 0)))))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7159 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 14355 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13841 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6)) (BS 3 (DG 8 1) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (DL 6)) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (DL 6))))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 14356 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13833 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (BS 3 (BP 3 (DG 6 0) (DN (SW 13885 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13885 2 1 0 3 [5,4,3,2,1,0,8,7,6]))) (DG 7 1)) (BS 3 (BP 3 (DG 6 0) (DN (SW 16007 3 1 0 2 [7,6,8,2,3,0,1,5,4]))) (DG 7 1))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 6 0) (DG 7 0)) (DG 7 1))))))))) (SB (SW 7638 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl76_ok : checkNarSlice certNarTbl 14357 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13834 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13886 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 13886 2 1 0 3 [5,4,3,2,1,0,8,7,6])))) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16432 3 1 0 2 [7,6,8,2,3,0,1,5,4]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DG 7 0)))))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13835 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (BS 3 (DG 8 1) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (DL 6)) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (DL 6))))))))) (DF 6) (DF 6) (DF 6) (SB (SW 7638 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl77_ok : checkNarSlice certNarTbl 14358 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13836 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (BS 3 (BP 3 (DN (SW 13887 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 13887 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1)) (BS 3 (BP 3 (DN (SW 18509 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)) (DG 7 1))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 7 0) (DG 6 0)) (DG 7 1))))))))) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 7638 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 14360 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13837 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (BS 3 (DG 7 1) (BP 3 (DN (SW 13888 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 13888 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))) (BS 3 (DG 6 1) (BP 3 (DN (SW 18511 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (BP 3 (DG 7 0) (DG 6 0)))))))))) (DF 6) (SB (SW 7638 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1)) (DF 7) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1766 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 14361 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13838 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6)) (BS 3 (DG 8 1) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (DL 6)) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (DL 6))))))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7638 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1769 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 8) (DF 1)) (SB (SW 1513 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 1862 0 2 0 0 [2,2,0,1,3,3,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1769 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl80_ok : checkNarSlice certNarTbl 14362 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13883 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18504 1 0 2 3 [3,4,5,0,1,2,7,6,8])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 3392 0 1 2 0 [0,1,3,4,6,7])) (DG 2 1))) (DG 1 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 472 1 2 0 0 [5,4,8])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 0 0 0 [5,3,2])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 3392 0 1 2 0 [0,1,3,4,6,7])) (DG 1 1))))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 1753 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 774 0 1 0 0 [6,1,0,3])) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2))) (DF 1)) (SB (SW 1515 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 2 0 0 [0,0,3,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,4,6])) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 14363 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13884 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18514 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 3392 2 1 3 0 [5,6,3,4,8,7])) (DG 2 1))) (DG 1 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,6])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 472 1 2 0 0 [4,3,6])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 774 2 1 0 0 [8,6,5,3])) (DG 1 1))))))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 472 1 3 0 0 [3,4,8])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 3 0 0 [3,4,8])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 774 3 1 0 0 [6,8,7,4])) (DG 2 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2))) (DF 1)) (DF 0) (SB (SW 4072 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4072 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0)) (SB (SW 1120 2 3 0 0 [3,5,6,4,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 14364 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13848 0 1 3 2 [0,2,1,3,5,4,6,7,8])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12530 1 3 0 2 [5,3,4,0,2,1,7,6])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 1753 1 0 0 0 [7,7,4,3,6,0,1]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 472 1 0 0 0 [4,3,1]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1515 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2458 1 2 3 0 [0,3,1,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [1,6,8])) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 14365 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13847 0 1 3 2 [0,2,1,3,5,4,6,7,8])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16431 3 1 0 2 [7,6,8,5,3,4,2,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,8]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [4,5,8]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))))))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 14366 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13849 0 1 3 2 [0,2,1,4,3,7,8,5,6])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16439 3 1 2 0 [7,8,4,3,6,5,2,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [3,4,8]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 3 0 0 [3,4,8]))))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))))))) (DF 1)) (DF 0) (SB (SW 3861 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5215 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 14367 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13875 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12568 1 3 0 2 [5,3,4,0,2,1,7,6])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 1753 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))))))) (DF 1)) (DF 2) (SB (SW 786 2 1 0 0 [8,7,4,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 1515 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 2 0 0 [0,0,3,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,4,6])) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 14368 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13874 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18444 1 3 0 2 [5,3,4,7,6,8,0,2,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 9468 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 472 1 0 0 0 [4,3,1])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))))))) (DF 1)) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [3,5,7,6])) (DF 0))
]
private theorem sl87_ok : checkNarSlice certNarTbl 14369 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13876 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18455 1 3 2 0 [4,3,7,8,5,6,0,2,1])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 1375 1 3 0 0 [5,5,3,4,6,7])) (DG 2 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 1375 1 3 0 0 [5,5,3,4,6,7])) (DG 2 1)))) (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))))))) (DF 1)) (DF 0) (SB (SW 4073 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4073 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0)) (DF 2) (SB (SW 373 1 2 0 0 [7,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl88_ok : checkNarSlice certNarTbl 14370 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13889 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 18513 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)) (DG 7 1)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 3392 0 1 2 0 [0,1,2,3,4,5])) (DG 6 0)) (DG 7 1)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1753 1 0 0 0 [5,5,3,2,4,0,1])) (DG 6 0)) (DG 6 1))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 6 0)) (DG 7 1))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 774 0 1 0 0 [4,1,0,2])) (DG 6 0)) (DG 7 1)))))))) (DF 1)) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (SB (SW 1515 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 471 3 2 0 0 [6,8,4])) (DF 0))
]
private theorem sl89_ok : checkNarSlice certNarTbl 14371 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13890 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 18514 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 3392 0 1 2 0 [0,1,2,3,4,5])) (DG 6 0))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 7 1) (BP 3 (DN (SW 1753 1 0 0 0 [5,5,3,2,4,0,1])) (DG 6 0)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 6 0)))) (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 774 0 1 0 0 [4,1,0,2])) (DG 6 0))))))))) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 3813 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6)) (SB (SW 1515 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,4])) (DF 0))
]
private theorem sl90_ok : checkNarSlice certNarTbl 14372 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13885 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 16007 3 1 0 2 [7,6,8,2,3,0,1,5,4]))) (DG 7 1)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 7 0)) (DG 7 1)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1753 1 0 0 0 [5,5,3,2,4,0,1]))) (DG 6 1))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 472 1 0 0 0 [3,2,1]))) (DG 7 1))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DG 7 0)) (DG 7 1)))))))) (DF 1)) (SB (SW 3813 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1515 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,4])) (DF 0))
]
private theorem sl91_ok : checkNarSlice certNarTbl 14373 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13886 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16432 3 1 0 2 [7,6,8,2,3,0,1,5,4])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DG 7 0))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 1753 1 0 0 0 [5,5,3,2,4,0,1]))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 472 1 0 0 0 [3,2,1]))))) (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DG 7 0))))))))) (DF 1)) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1983 2 1 3 0 [4,5,7])) (DF 0))
]
private theorem sl92_ok : checkNarSlice certNarTbl 14374 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13887 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 18509 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)) (DG 7 1)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 6 0)) (DG 7 1)) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1753 1 0 0 0 [5,5,3,2,4,0,1])) (DG 6 0)) (DG 6 1))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 6 0)) (DG 7 1))) (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 7 0) (DG 6 0)) (DG 7 1)))))))) (DF 1)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 5411 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (SB (SW 1515 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 954 1 2 0 0 [0,0,2,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,4])) (DF 0))
]
private theorem sl93_ok : checkNarSlice certNarTbl 14375 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13888 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 18511 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 7 0) (DG 6 0))) (DG 1 1)))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 7 1) (BP 3 (DN (SW 1753 1 0 0 0 [5,5,3,2,4,0,1])) (DG 6 0)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 472 1 0 0 0 [3,2,1])) (DG 6 0)))) (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DG 7 0) (DG 6 0))))))))) (DF 1)) (DF 6) (SB (SW 5411 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 373 1 2 0 0 [0,3,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13842 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16391 2 1 3 0 [7,8,6,4,5,3,1,0,2]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 14376 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13843 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16416 2 1 3 0 [5,6,3,4,8,7,1,0,2]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 0) (SB (SW 3816 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4074 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13844 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16423 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (SB (SW 9531 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0))
]
private theorem sl95_ok : checkNarSlice certNarTbl 14378 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13845 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 18263 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1766 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 3 0 0 [3,5,7,6])) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DN (SW 13846 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16430 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 0) (SB (SW 4932 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5314 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0)) (DF 2) (SB (SW 1754 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 14380 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13850 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13859 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (SB (SW 6268 1 0 2 0 [5,3,4,2,1,7,6,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13851 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 12094 0 1 2 3 [0,1,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 4683 1 0 2 0 [7,3,4,6,0,2,1,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 3003 3 0 2 0 [5,7,6,2,0,4])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 3 1 0 0 [2,6,7,0,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl97_ok : checkNarSlice certNarTbl 14382 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13852 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13861 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 0) (SB (SW 5109 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (SB (SW 1337 1 2 0 0 [7,7,4,3,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13859 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 12094 0 1 2 3 [0,1,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 744 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1071 3 1 0 0 [2,6,0,5,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl98_ok : checkNarSlice certNarTbl 14384 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13861 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 0) (SB (SW 3864 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13853 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 9551 1 0 2 0 [5,3,4,0,2,1,7,6,8]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 14387 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13854 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 1730 1 0 0 0 [7,7,5,3,6,0,2]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,6])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13855 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 1596 1 2 0 0 [7,7,4,3,8,5,6]))))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 4075 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 14389 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13856 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13857 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 746 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 14391 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13858 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 4934 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13862 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 13871 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (SB (SW 5035 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 14393 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13869 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16438 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (DF 6) (SB (SW 5035 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DN (SW 13870 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 16439 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 5035 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1983 3 1 2 0 [6,7,5])) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 14395 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13871 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13863 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 15943 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DG 7 1))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (SB (SW 5035 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 14397 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13864 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16393 3 1 2 0 [7,8,6,3,2,5,4,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13865 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (DF 6) (DF 6) (SB (SW 5035 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 14399 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13866 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16435 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 7639 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DN (SW 13867 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 16437 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (SB (SW 7639 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1754 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 14401 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13868 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7639 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 13872 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18432 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))))) (DF 7) (DF 0) (DF 0) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 740 0 2 0 0 [3,4,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 792 1 2 0 0 [5,4,7,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1766 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 2 0 0 [3,4,7,6])) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 14403 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 13873 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 18443 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 773 2 3 0 0 [3,5,6,4])) (DG 2 1))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3866 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4076 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0)) (DF 2) (SB (SW 792 1 2 0 0 [4,3,5,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13881 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 18454 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DG 7 1)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6)) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 472 3 2 0 0 [6,8,4])) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 14405 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13882 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 18455 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7160 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6)) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 473 3 2 0 0 [6,8,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13877 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 15997 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DG 7 1)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (SB (SW 5412 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 2 0 0 [2,3,5,4])) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 14407 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13878 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16424 3 1 2 0 [7,8,6,3,2,5,4,0,1])))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 2 0 0 [2,3,5,4])) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (BP 3 (DN (SW 13879 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 18452 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DG 7 1)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DN (SW 740 0 2 0 0 [2,3,4,5])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 5412 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 2 0 0 [2,3,5,4])) (DF 0))
]
private theorem sl110_ok : checkNarSlice certNarTbl 14409 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 13880 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 18453 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0))) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1)))))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DL 3) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 6 0)) (BP 3 (DN (SW 740 0 2 0 0 [2,3,4,5])) (DG 6 0))) (DG 1 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 5412 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1766 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 1 2 0 0 [2,3,5,4])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13891 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 8 1)) (DG 2 0)) (BS 3 (DG 8 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2348 3 0 2 0 [5,3,0,1,8])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [4,8,5])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 2 1 0 0 [1,6,7,0,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 14411 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13892 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 0) (SB (SW 5037 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [3,6,4])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13894 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 9552 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DG 8 0)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2508 0 2 3 0 [3,0,1,2,8])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 2 1 0 0 [1,6,7,0,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 14413 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13893 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1730 1 0 0 0 [7,7,5,3,6,0,2])) (DR 8)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 3 0 0 [3,0,2,6])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13895 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1729 1 2 0 0 [7,7,4,3,8,5,6])) (DG 6 0)) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 5112 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1354 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 14415 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13898 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (BS 3 (BP 3 (DG 6 0) (DN (SW 13908 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 5036 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1336 1 0 0 0 [5,5,3,2,4,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1421 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 2 1 0 0 [1,4,5,0,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13896 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13909 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1336 1 0 0 0 [5,5,3,2,4,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 14417 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13899 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (BS 3 (DG 8 1) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 6) (DF 6) (DF 6) (SB (SW 5036 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1421 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 2 1 0 0 [1,4,5,0,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13897 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DL 6)) (BS 3 (DG 8 1) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1421 2 0 0 0 [3,5,4,2,1,0])) (DF 0) (DF 0) (SB (SW 721 2 0 0 0 [3,2,2,1])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1747 2 1 0 0 [1,4,5,0,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 14419 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13908 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (SB (SW 3814 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 744 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1071 2 1 0 0 [1,4,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13909 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 3 (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 3 0) (BP 3 (DG 3 1) (DN (SW 12095 0 1 2 3 [0,1,2,3,4,5,6,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl116_ok : checkNarSlice certNarTbl 14421 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12096 0 1 2 3 [0,1,2,3,4,5,6,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 7) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13900 0 1 3 2 [0,2,1,3,5,4,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9553 1 0 2 0 [5,3,4,0,2,1,7,6,8]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1730 1 0 0 0 [7,7,4,3,6,0,1]))) (DG 2 0))) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 745 0 2 0 0 [3,0,1,6])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl117_ok : checkNarSlice certNarTbl 14424 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13901 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13902 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1730 1 0 0 0 [5,5,3,2,4,0,1])) (DG 8 0)) (DL 6))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 14426 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13903 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1730 1 0 0 0 [5,5,3,2,4,0,1]))) (DG 6 1))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3859 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13904 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 1730 1 0 0 0 [5,5,3,2,4,0,1]))))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 14428 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13905 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1730 1 0 0 0 [5,5,3,2,4,0,1]))) (DL 6))) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (SB (SW 3859 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 745 0 2 0 0 [2,0,1,4])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 13906 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (SB (SW 5260 2 1 0 0 [8,5,4,7,3,2,1,0])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 746 0 2 0 0 [2,0,1,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 724 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 14430 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13907 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13910 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15712 1 2 3 0 [4,5,3,7,8,6,0,1,2]))) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 9503 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (SB (SW 9601 1 2 0 0 [5,4,3,7,8,6,0,1,2]))) (SB (SW 1747 0 1 0 0 [6,1,0,7,7,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 1771 1 0 0 0 [7,7,4,3,6,0,1]))) (SB (SW 1747 0 2 0 0 [3,0,1,4,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1771 2 0 0 0 [4,4,7,6,3,1,0]))) (SB (SW 1074 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (SB (SW 405 1 2 0 0 [0,4,1])) (SB (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 14432 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13911 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14751 1 3 2 0 [5,4,3,7,8,6,0,2,1])) (DG 2 1)) (DG 5 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 9503 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 0 1 0 0 [6,1,0,7,7,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 1771 1 0 0 0 [7,7,4,3,6,0,1]))) (SB (SW 1747 0 2 0 0 [3,0,1,4,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1771 2 0 0 0 [4,4,7,6,3,1,0]))) (SB (SW 1074 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (SB (SW 405 1 2 0 0 [0,4,1])) (SB (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13912 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15955 1 2 3 0 [4,5,3,7,8,6,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (SB (SW 1747 0 1 0 0 [6,1,0,7,7,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 8)) (SB (SW 1747 0 2 0 0 [3,0,1,4,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 1074 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 14434 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13913 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15931 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 2) (SB (SW 9503 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 0 1 0 0 [6,1,0,7,7,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 8)) (SB (SW 1747 0 2 0 0 [3,0,1,4,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 1074 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13919 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 1771 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1729 1 0 0 0 [7,7,5,3,6,0,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 9504 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 9604 1 0 3 0 [4,3,5,0,1,2,7,6,8]))) (SB (SW 1354 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1581 3 0 0 0 [5,7,6,3,2,0]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 1580 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 14436 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13953 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (SB (SW 1571 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 5034 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 1466 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8]))) (SB (SW 1466 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1772 2 3 0 0 [3,3,5,6,4,8,7])))
]
private theorem sl124_ok : checkNarSlice certNarTbl 14438 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13914 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 9601 1 2 0 0 [5,4,3,7,8,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9548 1 2 0 0 [5,4,3,7,8,6,0,1,2]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 0 1 0 0 [6,1,0,7,7,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 1771 1 0 0 0 [7,7,4,3,6,0,1]))) (SB (SW 1747 0 2 0 0 [3,0,1,4,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1771 2 0 0 0 [4,4,7,6,3,1,0]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13920 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (SB (SW 9505 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 9603 1 0 3 0 [4,3,5,0,1,2,7,6,8]))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1771 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1584 0 3 0 0 [3,0,2,5,6,7]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 1771 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 14439 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13957 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 5099 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1571 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 3 1 0 0 [6,8,7,5,5,4,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1771 1 3 0 0 [5,5,3,4,6,7,8]))) (SB (SW 1747 3 2 0 0 [4,7,8,3,3,6,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1771 2 3 0 0 [3,3,5,6,4,8,7]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13915 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9601 1 2 0 0 [5,4,3,7,8,6,0,1,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1747 0 1 0 0 [6,1,0,7,7,3,4])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 1771 1 0 0 0 [7,7,4,3,6,0,1]))) (SB (SW 1747 0 2 0 0 [3,0,1,4,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1771 2 0 0 0 [4,4,7,6,3,1,0]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 14441 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13965 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 15713 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DG 7 1))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (SB (SW 5099 1 2 0 0 [7,3,2,5,4,6,0,1])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (SB (SW 5099 1 2 0 0 [7,3,2,5,4,6,0,1]))) (SB (SW 1747 0 1 0 0 [4,1,0,5,5,2,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1771 1 0 0 0 [5,5,3,2,4,0,1]))) (SB (SW 1747 0 2 0 0 [2,0,1,3,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1771 2 0 0 0 [3,3,5,4,2,1,0]))) (SB (SW 1074 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (SB (SW 405 1 2 0 0 [0,3,1])) (SB (SW 1571 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13916 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 11867 1 2 0 3 [3,2,5,4,0,1,7]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 8)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 7)) (SB (SW 1074 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 6) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl127_ok : checkNarSlice certNarTbl 14443 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13958 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (SB (SW 5099 1 2 0 0 [7,3,2,5,4,6,0,1])) (DF 6) (DF 6) (SB (SW 5099 1 2 0 0 [7,3,2,5,4,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1747 0 1 0 0 [4,1,0,5,5,2,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (SB (SW 1771 1 0 0 0 [5,5,3,2,4,0,1]))) (SB (SW 1747 0 2 0 0 [2,0,1,3,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1771 2 0 0 0 [3,3,5,4,2,1,0]))) (DF 6) (DF 0) (DF 0) (DF 6) (SB (SW 1571 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13917 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15958 1 2 3 0 [4,5,3,7,8,6,0,1,2]))))) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 4 1)) (DG 4 0))))) (DL 0))) (DF 8) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 5)) (SB (SW 3277 3 2 1 0 [2,6,8,0,5,3])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 14445 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13918 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15981 1 2 3 0 [3,4,5,6,7,8,0,1,2]))))) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))))) (DL 0))) (SB (SW 7538 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 4)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13921 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (DL 0))) (SB (SW 1771 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1729 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9504 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (SB (SW 1354 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (SB (SW 1581 3 0 0 0 [5,7,6,3,2,0]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 1580 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 14447 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13922 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9505 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1771 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (SB (SW 349 0 3 0 0 [3,2,5])) (DF 0) (SB (SW 375 0 3 0 0 [3,2,7])) (DF 0) (SB (SW 1584 0 3 0 0 [3,0,2,5,6,7]))) (DF 2) (DF 0) (DF 0) (DF 2) (SB (SW 1771 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13923 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 14779 1 2 3 0 [4,5,3,7,8,6,0,1,2])))) (DG 1 1)) (DG 4 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0))))) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 5) (DF 0) (DF 5) (DF 0) (DF 5)) (SB (SW 1337 1 3 0 0 [0,0,3,5,2,7])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl130_ok : checkNarSlice certNarTbl 14449 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 13924 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12303 2 1 3 0 [7,8,4,5,3,1,0,2]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 773 2 3 0 0 [1,6,8,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 4 0) (BP 3 (DG 2 1) (DN (SW 13925 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16417 2 1 3 0 [5,6,3,4,8,7,1,0,2]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (SB (SW 3816 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 13926 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16382 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1)))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (SB (SW 740 3 2 0 0 [2,1,8,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl131_ok : checkNarSlice certNarTbl 14451 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13927 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 1729 1 0 0 0 [7,7,5,3,6,0,2]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 1354 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13928 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (DN (SW 6250 1 2 0 0 [5,4,3,7,6,0,1,2]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13929 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (DN (SW 1596 1 2 0 0 [7,7,4,3,8,5,6]))))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl132_ok : checkNarSlice certNarTbl 14454 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13930 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13931 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1)))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13932 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3))
]
private theorem sl133_ok : checkNarSlice certNarTbl 14457 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13933 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 15956 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DG 7 1))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (SB (SW 5109 1 2 0 0 [7,3,2,5,4,6,0,1])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (DF 8)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 1337 1 2 0 0 [0,0,2,3,1,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13934 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16405 3 1 2 0 [7,8,6,3,2,5,4,0,1]))))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (SB (SW 1337 1 2 0 0 [0,0,2,3,1,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 13935 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6))))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1)))))) (DL 0))) (DF 8) (DF 6) (DF 6) (SB (SW 5109 1 2 0 0 [7,3,2,5,4,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 14460 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 13936 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (DN (SW 1729 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1)))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 9504 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 1354 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 5) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 0) (BP 2 (BS 3 (BP 3 (DN (SW 13937 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1)))))) (DL 0))) (DF 1) (SB (SW 9505 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (SB (SW 349 0 3 0 0 [3,2,5])) (DF 0) (DF 4) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 14463 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14009 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 1772 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1585 2 3 0 0 [3,5,6,4,8,7])))
]
private theorem sl136_ok : checkNarSlice certNarTbl 14465 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 13938 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 9604 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9556 1 0 2 0 [5,3,4,0,2,1,7,6,8]))) (DG 1 0))) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1771 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1729 1 0 0 0 [7,7,4,3,6,0,1]))) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1354 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1581 2 0 0 0 [4,7,6,3,1,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1580 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 14466 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14016 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 1771 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1729 1 3 0 0 [5,5,3,4,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 5112 1 3 2 0 [0,4,3,2,7,8,5,6])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1580 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 1354 3 2 0 0 [4,7,8,3,6,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1581 2 3 0 0 [3,5,6,4,8,7]))),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13939 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 1771 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1729 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9604 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (DF 2)) (SB (SW 1354 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1581 2 0 0 0 [4,7,6,3,1,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1580 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 14467 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14028 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 1771 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1729 1 0 0 0 [5,5,3,2,4,0,1]))) (DG 6 1))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5112 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (SB (SW 5112 1 0 2 0 [7,2,3,6,0,1,5,4]))) (SB (SW 1354 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1581 2 0 0 0 [3,5,4,2,1,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1580 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13940 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 1729 1 0 0 0 [5,5,3,2,4,0,1]))))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 14469 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14017 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 1771 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1729 1 0 0 0 [5,5,3,2,4,0,1]))) (DL 6))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5112 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (SB (SW 5112 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1354 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1581 2 0 0 0 [3,5,4,2,1,0]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1580 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 13941 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 9603 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 9555 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1771 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2)) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 1584 0 3 0 0 [3,0,2,5,6,7]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1771 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 14471 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14037 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 5037 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1771 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1771 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (SB (SW 349 2 3 0 0 [3,6,4])) (DF 0) (SB (SW 375 2 3 0 0 [3,6,7])) (DF 0) (SB (SW 1584 2 3 0 0 [3,5,6,4,8,7]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 13942 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9603 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1771 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (SB (SW 349 0 2 0 0 [3,1,4])) (DF 0) (SB (SW 375 0 2 0 0 [3,1,7])) (DF 0) (SB (SW 1584 0 2 0 0 [3,0,1,4,6,7]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1771 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 14473 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 14043 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 5037 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 7) (DF 6) (SB (SW 5037 1 0 2 0 [7,2,3,6,0,1,5,4]))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1771 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 1584 0 2 0 0 [2,0,1,3,4,5]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1771 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 14044 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (SB (SW 5037 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (SB (SW 5037 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1771 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (SB (SW 1355 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 1584 0 2 0 0 [2,0,1,3,4,5]))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1771 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 14475 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DG 6 0) (DN (SW 13943 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0) (DF 7)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DG 2 1) (DG 8 1)))) (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DG 2 1) (DN (SW 14047 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12283 1 2 3 0 [4,5,3,7,8,0,1,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 773 2 3 0 0 [1,6,8,2])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 14048 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16146 1 2 3 0 [3,4,5,6,7,8,0,1,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (SB (SW 7152 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 14477 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DN (SW 11627 0 1 3 2 [0,2,1,5,4,8])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DN (SW 14049 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12125 1 3 2 0 [5,4,3,7,8,0,2,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 8) (BP 3 (DN (SW 395 3 0 0 0 [8,2,1])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 740 3 2 0 0 [2,1,8,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14050 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DG 1 1) (DN (SW 1743 1 0 0 0 [7,7,5,3,6,0,2])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1354 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 14480 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 8 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14051 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 8 0)) (BP 2 (DG 1 1) (DN (SW 9561 2 1 0 0 [8,7,6,4,5,3,1,0,2])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14052 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DG 1 1) (DN (SW 1911 1 2 0 0 [7,7,4,3,8,8,5,6])))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 14482 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11483 0 1 3 2 [0,2,1,4,8])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14053 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 509 0 3 0 0 [1,2,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2193 1 0 3 0 [4,3,1,2])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 2043 2 0 3 0 [6,8,2])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14054 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (DL 0))) (SB (SW 349 0 3 0 0 [6,2,8])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 340 0 3 0 0 [6,2,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DL 7))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl146_ok : checkNarSlice certNarTbl 14484 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 11483 0 1 3 2 [0,2,1,3,8])) (DG 2 1)) (DG 2 0))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14055 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (DG 2 0)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 509 0 3 0 0 [1,2,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 719 3 1 0 0 [6,7,5,3])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (DG 0 1)) (DL 5))) (DL 0)))) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (DG 6 1))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14056 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14778 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DG 7 1)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (SB (SW 7154 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6) (DF 8)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (SB (SW 1168 1 2 0 0 [0,2,3,1,1,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl147_ok : checkNarSlice certNarTbl 14486 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DG 6 0) (DG 8 0)))) (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DG 6 0) (DN (SW 14057 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 15990 3 1 2 0 [7,8,6,3,2,5,4,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (SB (SW 1168 1 2 0 0 [0,2,3,1,1,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (DL 6))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14058 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DL 6)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (DL 0))) (DF 8) (DF 6) (DF 6) (SB (SW 7154 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl148_ok : checkNarSlice certNarTbl 14488 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 14059 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 1743 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 9482 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1354 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14074 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 1777 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1744 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1777 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1744 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 3870 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 14490 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14060 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 9608 2 1 0 0 [8,7,6,4,5,3,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 9569 2 1 0 0 [8,7,6,4,5,3,1,0,2]))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1776 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1743 1 0 0 0 [7,7,4,3,6,0,1]))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1354 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1777 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14061 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 1776 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1743 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9608 2 1 0 0 [8,7,6,4,5,3,1,0,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1354 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1777 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 14492 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14079 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 1776 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1743 1 3 0 0 [5,5,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 3869 1 3 2 0 [0,4,3,7,8,5,6])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1777 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1354 3 2 0 0 [4,7,8,3,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14087 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 1776 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DN (SW 1743 1 0 0 0 [5,5,3,2,4,0,1]))) (DG 6 1)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3869 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6) (SB (SW 3869 1 0 2 0 [7,2,3,0,1,5,4]))) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1354 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1777 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl151_ok : checkNarSlice certNarTbl 14494 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DG 6 0) (DN (SW 14062 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (BP 3 (DG 6 0) (DN (SW 1743 1 0 0 0 [5,5,3,2,4,0,1])))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14088 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 1776 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DN (SW 1743 1 0 0 0 [5,5,3,2,4,0,1]))) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3869 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (SB (SW 3869 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1354 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1777 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl152_ok : checkNarSlice certNarTbl 14496 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14063 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 9632 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 9589 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1776 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1776 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 14100 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 3868 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (SB (SW 349 0 2 0 0 [6,1,8])) (DF 6) (SB (SW 303 0 1 0 0 [6,0,7])) (DF 6) (SB (SW 3868 1 0 2 0 [7,2,3,0,1,5,4]))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1776 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1355 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1776 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl153_ok : checkNarSlice certNarTbl 14498 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 14101 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 3868 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (SB (SW 3868 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1776 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1355 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 1776 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 2043 3 0 2 0 [6,8,1]))) (BP 3 (DG 6 0) (DN (SW 14064 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 349 0 2 0 0 [6,1,8])) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 6867 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl154_ok : checkNarSlice certNarTbl 14500 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11484 0 1 3 2 [0,2,1,4,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14070 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 6240 1 0 3 0 [4,3,5,0,1,2,7,6])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 509 0 3 0 0 [1,2,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 5587 1 2 0 0 [7,5,4,3,8,6,0,2])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1804 1 0 0 0 [7,4,5,3,6,0,2])) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 5587 1 2 3 0 [0,3,4,5,1,2,7,6])) (DR 2)) (DL 2)) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1804 1 3 0 0 [0,3,2,4,1,6,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 496 0 3 0 0 [0,2,7])) (DF 0) (DF 0) (SB (SW 1355 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl155_ok : checkNarSlice certNarTbl 14502 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14093 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4452 1 0 3 0 [7,4,3,6,0,1,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6)))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4452 1 2 3 0 [0,3,4,1,7,6,2])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9632 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 496 0 2 0 0 [0,1,7])) (DF 0) (DF 0) (SB (SW 1355 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl156_ok : checkNarSlice certNarTbl 14503 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14096 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 0) (DF 0) (DF 1) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8612 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8577 1 2 0 0 [7,4,3,8,5,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0)))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8577 1 3 0 0 [5,3,4,6,7,8,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 496 0 2 0 0 [0,1,5])) (DF 0) (DF 0) (SB (SW 1355 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl157_ok : checkNarSlice certNarTbl 14504 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11512 2 3 1 0 [6,5,3,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11512 1 3 2 0 [4,3,5,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3359 1 2 3 0 [3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (SB (SW 6463 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (SB (SW 6463 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1728 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (SB (SW 1539 1 3 0 0 [5,5,3,4,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1728 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (SB (SW 1539 2 3 0 0 [3,3,5,6,4,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 14505 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,6])) (DG 2 1)) (BP 3 (DN (SW 2020 1 2 0 0 [4,3,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [7,6,3])) (DG 2 1)) (BP 3 (DN (SW 2020 2 1 0 0 [7,6,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11433 1 2 0 3 [4,3,5,2])) (DG 2 1)) (BP 3 (DN (SW 3363 1 2 0 0 [4,3,7,6,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (SB (SW 6243 1 2 0 0 [5,4,3,8,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 1 1)) (BP 2 (DN (SW 506 1 0 0 0 [5,3,2])) (DG 1 1))) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 4097 0 1 3 0 [6,0,2,7,3,4,8])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [6,0,7,7,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4097 0 2 3 0 [3,1,2,4,6,7,5])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [3,1,4,4,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,7])) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 14506 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,6])) (DG 2 1)) (BP 3 (DN (SW 2020 1 2 0 0 [4,3,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [7,6,3])) (DG 2 1)) (BP 3 (DN (SW 2020 2 1 0 0 [7,6,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11433 1 2 0 3 [4,3,5,2])) (DG 2 1)) (BP 3 (DN (SW 3363 1 2 0 0 [4,3,7,6,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (SB (SW 5805 2 1 0 0 [8,7,6,5,3,1,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 506 1 0 0 0 [5,3,2])) (DG 1 1))) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2350 0 1 3 0 [6,0,2,4,8])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [6,0,7,7,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4097 0 2 3 0 [3,1,2,4,6,7,5])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [3,1,4,4,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,7])) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 14507 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2020 1 3 0 0 [5,3,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,6])) (DG 2 1)) (BP 3 (DN (SW 2020 1 2 0 0 [4,3,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 2 3 0 [1,2,7])) (DG 2 1)) (BP 3 (DN (SW 2020 2 3 0 0 [7,6,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11433 1 2 0 3 [4,3,5,2])) (DG 2 1)) (BP 3 (DN (SW 15331 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (SB (SW 2350 0 1 2 0 [8,0,1,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 506 1 0 0 0 [5,3,2])) (DG 1 1))) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 4098 0 3 1 0 [6,2,0,7,8,5,4])) (DF 1) (DF 1) (SB (SW 980 0 3 0 0 [6,2,7,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 7300 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [3,1,4,4,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 7674 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (SB (SW 1091 1 2 0 0 [0,3,4,1,6])) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 14508 sl161 = true := rfl

private def st_14509 : NState := [(NF [0,1,0] [[],[2]] [] [] 6 7),(NF [0,2,0] [[],[2]] [] [] 7 7),(NF [0,3,0] [[],[2]] [] [] 7 7),(NF [1,0,1] [[2],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7)]
private def t3 : NarTree := (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 3 0 [0,2,5])) (DG 2 1)) (BP 3 (DN (SW 11638 2 3 1 0 [7,6,4,3,1,0])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 2 3 0 [1,2,7])) (DG 2 1)) (BP 3 (DN (SW 11433 1 3 0 2 [5,3,4,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11433 1 2 0 3 [4,3,5,2])) (DG 2 1)) (BP 3 (DN (SW 15330 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (SB (SW 5778 1 2 0 0 [8,5,4,3,7,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 506 1 0 0 0 [5,3,2])) (DG 1 1))) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 2350 0 2 3 0 [3,1,2,6,8])) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 395 2 0 0 0 [4,1,0])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 5776 1 3 0 0 [6,4,5,3,7,0,2,1])) (DF 1) (DF 1) (SB (SW 1862 1 3 0 0 [6,6,4,5,7,7,8])) (DF 1) (DF 1) (DF 1))
private theorem t3_ok : checkNarTree certNarTbl st_14509 1 t3 = true := rfl
private def t2 : NarTree := FR 0 t3 (SB (SW 6389 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,6])) (SB (SW 3754 1 2 3 0 [0,4,5,1,6,2,8])) (DF 0) (DF 0) (DF 0)
private theorem t2_ok : checkNarTree certNarTbl st_14509 0 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private theorem st_14509_ok : ∃ st tr, certNarTbl.get 14509 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14509) (tr := t2) rfl (checkNarRoot_of rfl t2_ok)

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1)) (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [6,5,3])) (DG 2 1)) (BP 3 (DN (SW 2020 2 1 0 0 [6,5,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11505 1 2 0 3 [4,3,5,2,7])) (DG 2 1)) (BP 3 (DN (SW 3363 1 2 0 0 [4,3,6,5,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (SB (SW 8540 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (DG 0 0)) (BS 1 (DL 7) (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 395 1 0 0 0 [7,0,2])) (DG 1 1))) (DG 0 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2350 0 1 3 0 [5,0,2,4,8])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [5,0,6,6,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2350 0 2 3 0 [3,1,2,6,7])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [3,1,4,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,6])) (SB (SW 918 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 14510 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2020 2 3 0 0 [6,5,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1)) (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [8,7,3])) (DG 2 1)) (BP 3 (DN (SW 2020 2 3 0 0 [6,5,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [8,7,3])) (DG 2 1)) (BP 3 (DN (SW 15521 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (SB (SW 5206 0 1 2 0 [7,0,1,8,3,4,5,6])) (DF 2) (DF 2) (SB (SW 980 0 1 0 0 [7,0,8,8,3])) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 5206 0 3 1 0 [5,2,0,6,7,8,3,4])) (DF 1) (DF 1) (SB (SW 980 0 3 0 0 [5,2,6,6,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 5206 0 2 3 0 [3,1,2,4,5,6,7,8])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [3,1,4,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 7681 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (SB (SW 1091 1 2 0 0 [0,3,4,1,5])) (SB (SW 918 1 2 0 0 [0,3,4,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 14511 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DN (SW 2089 0 1 2 0 [0,1,4]))) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 8 0)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 1 1)) (DL 8)) (DG 0 1)) (DL 7))) (DL 0))))) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [6,5,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 2 0 0 [4,3,6,5,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2881 0 1 3 0 [5,0,2,6,4,7])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [5,0,6,6,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2881 0 2 3 0 [3,1,2,4,6,8])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [3,1,4,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,3,4,1,6])) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 14512 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 3 0 0 [6,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 3 0 0 [6,5,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 15521 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 4895 3 1 0 0 [6,8,7,4,3,5,2,0])) (DF 1) (DF 1) (SB (SW 880 3 0 0 0 [6,6,7,5,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 5207 0 2 3 0 [3,1,2,4,5,6,7,8])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [3,1,4,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 3753 3 2 1 0 [2,7,1,6,5,0,4])) (DF 0) (DF 0) (SB (SW 1091 1 2 0 0 [0,3,4,1,5])) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl165_ok : checkNarSlice certNarTbl 14514 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 3 0 0 [4,3,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 3 0 0 [4,3,7])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11505 1 3 0 2 [4,3,7,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 3 0 0 [4,3,8,7,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 1) (SB (SW 4894 3 1 0 0 [6,8,7,5,4,3,2,0])) (DF 1) (DF 1) (SB (SW 3050 3 0 1 0 [6,7,2,1,5,3])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 3641 3 0 2 0 [4,8,7,3,2,1,5])) (DF 0) (DF 0) (SB (SW 880 3 0 0 0 [4,4,7,3,2])) (DF 0) (DF 0) (DF 0)) (SB (SW 1302 3 1 0 0 [2,7,8,0,4,3])) (DF 0) (DF 0) (SB (SW 3188 1 3 2 0 [0,3,4,2,1,5])) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl166_ok : checkNarSlice certNarTbl 14515 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 8 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2020 1 3 0 0 [4,2,8])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1)) (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [6,5,2])) (DG 7 1)) (BP 3 (DN (SW 2020 2 1 0 0 [6,5,2])) (DG 7 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 2 0 0 [3,2,6,5,0,1])) (DG 8 0)) (BP 3 (DN (SW 3363 1 2 0 0 [3,2,6,5,0,1])) (DG 8 0))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 4) (SB (SW 2350 0 1 2 0 [8,0,1,4,7])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 3363 1 2 0 0 [3,2,6,5,0,1])) (DG 1 1))) (DG 0 1)))) (DL 0)))) (DF 4) (DF 8) (DF 4)) (SB (SW 1413 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,6])) (SB (SW 918 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 2882 0 1 3 0 [5,0,6,3,7,8])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [5,0,6,6,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2882 0 2 3 0 [2,1,3,6,4,8])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [2,1,3,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl167_ok : checkNarSlice certNarTbl 14516 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1)) (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [6,5,2])) (DG 7 0)) (BP 3 (DN (SW 2020 2 1 0 0 [6,5,2])) (DG 7 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 2 0 0 [8,7,5])) (DG 7 0)) (BP 3 (DN (SW 3363 1 2 0 0 [3,2,6,5,0,1])) (DG 7 0))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 4) (SB (SW 4098 0 2 1 0 [7,1,0,8,5,3,4])) (DF 4) (DF 4) (SB (SW 980 0 2 0 0 [7,1,8,8,5])) (DF 4) (DF 7) (DF 4)) (DF 1) (SB (SW 2884 0 1 3 0 [5,0,6,3,7,8])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [5,0,6,6,2])) (DF 1) (DF 1) (DF 1)) (SB (SW 1413 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,6])) (SB (SW 918 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2882 0 2 3 0 [2,1,3,6,4,7])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [2,1,3,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl168_ok : checkNarSlice certNarTbl 14517 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2066 1 0 3 0 [2,4,7])) (DG 4 1)) (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [8,7,2])) (DG 6 1)) (BP 3 (DN (SW 11433 1 3 0 2 [4,2,3,1])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [8,7,2])) (DG 7 0)) (BP 3 (DN (SW 15360 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 7 0))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 4) (SB (SW 2350 0 1 2 0 [7,0,1,4,6])) (DF 4) (DF 4) (SB (SW 980 0 1 0 0 [7,0,8,8,2])) (DF 4) (DF 7) (DF 4)) (DF 1) (SB (SW 8522 1 3 0 0 [5,3,4,2,6,8,7,0,1])) (DF 1) (DF 1) (SB (SW 1862 1 3 0 0 [5,5,3,4,6,6,8])) (DF 1) (DF 1) (DF 1)) (SB (SW 7672 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (SB (SW 2780 1 2 3 0 [0,3,4,1,5,7])) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2882 0 2 3 0 [2,1,3,5,4,7])) (DF 0) (DF 0) (SB (SW 3871 0 2 3 0 [2,0,1,3,6,4,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl169_ok : checkNarSlice certNarTbl 14518 sl169 = true := rfl

private def st_14519 : NState := [(NF [0,1,0] [[],[2]] [] [] 6 7),(NF [0,2,0] [[],[2]] [] [] 7 7),(NF [1,0,1] [[2],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [3,0,3] [[2],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0],[0]] [] [] 7 7)]
private def t5 : NarTree := (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2020 1 3 0 0 [4,2,6])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2066 1 0 3 0 [2,4,6])) (DG 4 1)) (BP 3 (DN (SW 2020 1 3 0 0 [4,2,6])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [7,6,2])) (DG 6 0)) (BP 3 (DN (SW 11433 1 3 0 2 [4,2,3,1])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [7,6,2])) (DG 6 0)) (BP 3 (DN (SW 15329 1 3 2 0 [4,3,2,7,8,6,5,0,1])) (DG 6 0))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 1) (SB (SW 5777 1 3 0 0 [5,3,4,2,8,6,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (BP 3 (DN (SW 506 1 0 0 0 [3,2,1])) (DG 6 0))) (DG 0 1)))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2882 0 2 3 0 [2,1,3,5,4,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 1 0)) (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 506 3 0 0 0 [7,6,0])) (DR 4))) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 7673 1 2 3 0 [0,2,3,4,1,5,7,8,6])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (SB (SW 2780 1 2 3 0 [0,3,4,1,5,6])) (DF 0) (DF 0) (DF 0))
private theorem t5_ok : checkNarTree certNarTbl st_14519 8 t5 = true := rfl
private def t4 : NarTree := FR 3 t5 (DF 4) (SB (SW 4097 0 1 2 0 [6,0,1,7,2,4,8])) (DF 4) (DF 4) (SB (SW 980 0 1 0 0 [6,0,7,7,2])) (DF 4) (DF 6) (DF 4)
private theorem t4_ok : checkNarTree certNarTbl st_14519 0 t4 = true := checkNarTree_freeze_fast_of rfl t5_ok rfl
private theorem st_14519_ok : ∃ st tr, certNarTbl.get 14519 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14519) (tr := t4) rfl (checkNarRoot_of rfl t4_ok)

private def sl170 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 1987 0 1 2 0 [0,1,3]))) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 2089 0 1 2 0 [0,1,3]))) (BP 3 (DG 4 1) (DN (SW 2089 0 1 2 0 [0,1,3])))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 8 0)) (BP 3 (DG 4 1) (DG 8 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (SB (SW 582 0 2 0 0 [7,1,8,8])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (SB (SW 1413 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 7) (SB (SW 918 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 437 3 2 0 0 [4,8,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl170_ok : checkNarSlice certNarTbl 14520 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 8 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 1) (DG 4 1)) (BP 3 (DG 7 1) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 4) (TR (D (BS 0 (BP 0 (DR 8) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 0)))) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1974 0 1 2 0 [8,0,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (SB (SW 1413 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 8) (SB (SW 918 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 7) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [5,0,6,6,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [2,1,3,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl171_ok : checkNarSlice certNarTbl 14521 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 4 1)) (BP 3 (DG 8 0) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (BP 3 (DG 4 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 257 2 0 0 0 [8,7,1])) (DG 1 1)) (DL 8)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 0)))) (DF 4) (DF 4) (SB (SW 582 0 2 0 0 [7,1,8,8])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (SB (SW 1413 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 7) (SB (SW 918 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [2,1,3,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl172_ok : checkNarSlice certNarTbl 14522 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [6,5,2])) (DG 7 0)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 2 0 0 [3,2,6,5,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 1) (SB (SW 2883 0 1 3 0 [5,0,6,3,4,7])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [5,0,6,6,2])) (DF 1) (DF 1) (DF 1)) (SB (SW 1413 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,6])) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2885 0 2 3 0 [2,1,3,6,7,8])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [2,1,3,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl173_ok : checkNarSlice certNarTbl 14523 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11433 1 3 0 2 [4,2,3,1])) (DG 6 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 15360 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 1) (SB (SW 3252 1 3 0 0 [5,3,4,2,7,0])) (DF 1) (DF 1) (SB (SW 1539 1 3 0 0 [5,5,3,4,6,8])) (DF 1) (DF 1) (DF 1)) (SB (SW 5440 1 2 3 0 [0,2,3,4,1,5,6,7])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2883 0 2 3 0 [2,1,3,5,6,7])) (DF 0) (DF 0) (SB (SW 4090 0 2 3 0 [2,0,1,3,6,4,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl174_ok : checkNarSlice certNarTbl 14524 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 2089 0 1 2 0 [0,1,3]))) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 8 0)) (DG 4 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (SB (SW 4237 2 1 0 0 [8,6,5,4,7,1,0])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 424 2 1 0 0 [8,6,4])) (DG 1 1)) (DL 8)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 0))))) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (SB (SW 1413 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 360 3 2 0 0 [4,8,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DN (SW 1987 0 1 2 0 [0,1,3]))) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DN (SW 2089 0 1 2 0 [0,1,3]))) (BP 3 (DG 7 0) (DN (SW 2089 0 1 2 0 [0,1,3])))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 8 0)) (BP 3 (DG 7 0) (DG 8 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DG 7 0) (DG 7 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DG 7 0) (DG 7 0))) (DG 1 1))) (DG 0 1)))) (DL 0))) (SB (SW 582 0 1 0 0 [6,0,7,7])) (DF 7) (DF 7) (DF 6) (DF 7) (DF 6) (DF 7) (DF 7)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 6) (SB (SW 918 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl175_ok : checkNarSlice certNarTbl 14525 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 7 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 7 0)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 7 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 7 0)) (BP 3 (DG 8 0) (DG 7 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DG 7 0) (DG 7 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (BP 3 (DG 7 0) (DG 7 0))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 7) (SB (SW 3732 0 1 2 0 [6,0,1,7,3,8,5])) (DF 7) (DF 6) (SB (SW 582 0 1 0 0 [6,0,7,7])) (DF 6) (DF 7) (DF 7)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 6) (SB (SW 918 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DN (SW 2089 0 1 2 0 [0,1,3]))) (DL 6)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 8 0)) (DL 6)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (DL 6)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 7 0)) (DL 6)) (DG 1 1))) (DG 0 1)))) (DL 0))) (SB (SW 3732 0 1 2 0 [6,0,1,7,3,8,5])) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 3732 0 1 2 0 [6,0,1,7,3,8,5]))) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 6) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl176_ok : checkNarSlice certNarTbl 14527 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1987 0 1 2 0 [0,1,3])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 6 0)) (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 6 0)) (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [5,4,2])) (DG 6 0)) (BP 3 (DN (SW 2020 2 1 0 0 [5,4,2])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [7,6,2])) (DG 6 0)) (BP 3 (DN (SW 3363 1 2 0 0 [3,2,5,4,0,1])) (DG 6 0))) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 6) (SB (SW 7663 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 980 0 1 0 0 [6,0,7,7,2])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 2884 0 1 3 0 [4,0,5,3,6,8])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [4,0,5,5,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2884 0 2 3 0 [2,1,3,5,6,7])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [2,1,3,3,4])) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (SB (SW 918 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl177_ok : checkNarSlice certNarTbl 14529 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,3])) (DG 6 0)) (DL 6)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 6 0)) (DL 6)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [5,4,2])) (DG 6 0)) (DL 6)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 2 0 0 [3,2,5,4,0,1])) (DG 6 0)) (DL 6)) (DG 1 1))) (DG 0 1)))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 2885 0 1 3 0 [4,0,5,3,6,7])) (DF 1) (DF 1) (SB (SW 980 0 1 0 0 [4,0,5,5,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2885 0 2 3 0 [2,1,3,5,6,8])) (DF 0) (DF 0) (SB (SW 980 0 2 0 0 [2,1,3,3,4])) (DF 0) (DF 0) (DF 0)) (SB (SW 1413 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl178_ok : checkNarSlice certNarTbl 14530 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2089 0 1 2 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3370 2 3 1 0 [5,4,8,7,2,3])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11512 1 3 2 0 [3,2,4,0,1])) (DG 5 1)) (DG 3 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3359 1 2 3 0 [2,3,4,5,7,8])) (DG 6 0)) (DG 3 0)) (DG 1 1))) (DG 0 1)))) (DL 0))) (SB (SW 7697 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 0) (SB (SW 8222 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 6) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 4445 1 3 0 0 [4,2,3,5,8,6,0])) (DF 1) (DF 1) (SB (SW 1539 1 3 0 0 [4,4,2,3,5,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4445 2 3 0 0 [2,4,5,3,7,6,1])) (DF 0) (DF 0) (SB (SW 1539 2 3 0 0 [2,2,4,5,3,8])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl179_ok : checkNarSlice certNarTbl 14531 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15383 0 2 3 1 [1,2,0,5,6,7,8,3,4])) (DG 8 0)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15345 0 2 3 1 [1,2,0,5,6,7,8,3,4])) (DN (SW 15439 0 2 1 3 [1,0,2,5,6,3,4,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15436 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DN (SW 16934 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 3916 0 2 3 0 [3,0,1,2,4,5,8])) (DF 0) (DF 0) (SB (SW 2873 0 2 3 0 [3,1,2,4,5,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 8626 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15384 0 2 3 1 [1,2,0,5,6,8,7,3,4])) (DG 7 0)) (DG 2 0)) (DG 4 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 2 1 0 [1,0,5,6,3,4])) (DN (SW 3378 0 2 1 0 [1,0,5,6,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15450 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DN (SW 16933 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1360 0 2 0 0 [3,0,1,4,4,6])) (DF 0) (DF 0) (SB (SW 1351 0 2 0 0 [3,0,1,4,5,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 1888 1 2 0 0 [0,0,3,4,1,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl180_ok : checkNarSlice certNarTbl 14532 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15381 0 2 3 1 [1,2,0,5,6,7,8,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15344 0 2 3 1 [1,2,0,5,6,7,8,3,4])) (DN (SW 15443 0 2 1 3 [1,0,2,5,6,3,4,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15443 0 3 1 2 [2,0,1,7,8,4,3,5,6])) (DN (SW 16938 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 0) (SB (SW 7956 2 3 0 0 [3,6,5,4,8,7,1,2,0])) (DF 0) (DF 0) (SB (SW 4188 2 3 0 0 [3,6,5,4,8,1,0])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 1577 2 3 0 0 [1,5,6,2,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15385 0 2 3 1 [1,2,0,6,5,8,7,3,4])) (DG 4 1)) (DG 2 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15349 0 2 3 1 [1,2,0,6,5,8,7,3,4])) (DN (SW 15452 0 2 1 3 [1,0,2,5,6,3,4,8,7]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15451 0 3 1 2 [2,0,1,7,8,4,3,6,5])) (DN (SW 16940 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 8630 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1912 2 3 0 0 [3,3,5,6,4,4,8,7])) (DF 0) (DF 0) (SB (SW 1055 2 3 0 0 [3,5,6,4,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl181_ok : checkNarSlice certNarTbl 14534 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 15383 0 2 3 1 [1,2,0,5,6,7,8,3,4]))) (DG 2 0)) (DG 4 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 15345 0 2 3 1 [1,2,0,5,6,7,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 15436 0 3 1 2 [2,0,1,7,8,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 5923 1 0 2 0 [8,3,4,7,0,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 5181 0 2 3 0 [3,0,1,2,4,5,7,8])) (DF 0) (DF 0) (SB (SW 3895 0 2 3 0 [3,1,2,4,5,7,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 7694 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 15383 0 3 2 1 [2,1,0,7,8,5,6,3,4]))) (DG 2 0)) (DG 6 0)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 15345 0 3 2 1 [2,1,0,7,8,5,6,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 15439 0 3 1 2 [2,0,1,7,8,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 3682 2 1 0 0 [8,6,4,3,7,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (SB (SW 3917 0 2 3 0 [3,0,1,2,6,4,7])) (DF 0) (DF 0) (SB (SW 2875 0 2 3 0 [3,1,2,6,4,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 8622 1 3 2 0 [0,3,4,2,7,8,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl182_ok : checkNarSlice certNarTbl 14536 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 12268 3 2 1 0 [8,7,6,5,4,3,1,0]))) (DG 2 0)) (DG 4 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 3378 0 2 1 0 [1,0,5,6,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 15450 0 3 1 2 [2,0,1,7,8,3,4,5,6]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 8629 1 0 2 0 [7,3,4,0,2,1,8,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1360 0 2 0 0 [3,0,1,4,4,6])) (DF 0) (DF 0) (SB (SW 1351 0 2 0 0 [3,0,1,4,5,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 5450 1 2 3 0 [0,3,4,1,6,5,2,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 3377 0 3 2 0 [2,1,7,8,5,6]))) (DG 2 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 3377 0 3 2 0 [2,1,7,8,5,6]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 15443 0 3 1 2 [2,0,1,7,8,4,3,5,6]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 0) (SB (SW 7269 2 3 0 0 [3,6,5,4,8,7,1,2,0])) (DF 0) (DF 0) (SB (SW 3895 3 2 0 0 [4,8,7,3,6,2,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 1578 2 0 0 0 [8,6,5,7,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 1578 2 3 0 0 [1,5,6,2,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl183_ok : checkNarSlice certNarTbl 14538 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 15385 0 2 3 1 [1,2,0,6,5,8,7,3,4]))) (DG 2 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 3378 3 2 1 0 [8,7,6,5,4,3]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 15452 0 3 1 2 [2,0,1,7,8,4,3,6,5]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 8627 1 3 2 0 [0,4,3,2,7,8,1,5,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 1888 1 2 0 0 [7,7,4,3,8,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1360 3 2 0 0 [4,7,8,3,3,5])) (DF 0) (DF 0) (SB (SW 1351 3 2 0 0 [4,7,8,3,6,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 7 0) (DN (SW 16067 0 2 1 3 [1,0,5,6,2,3,4,7,8]))) (DG 4 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 3378 0 2 1 0 [1,0,5,6,2,3]))) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 15506 3 0 2 1 [7,8,1,0,5,6,4,2,3]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 4554 0 1 2 0 [7,0,4,3,8,5,6])) (DF 4) (DF 4) (DF 7) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 1888 1 2 0 0 [0,0,2,3,1,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1360 0 2 0 0 [2,0,1,3,3,6])) (DF 0) (DF 0) (SB (SW 1351 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl184_ok : checkNarSlice certNarTbl 14540 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16067 0 2 1 3 [1,0,5,6,2,3,4,7,8])) (DG 4 1)) (DG 4 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 2 1 0 [1,0,5,6,2,3])) (DN (SW 3378 0 2 1 0 [1,0,5,6,2,3]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 15506 3 0 2 1 [7,8,1,0,5,6,4,2,3])) (DN (SW 16949 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 1888 1 2 0 0 [0,0,2,3,1,1,6,5])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1360 0 2 0 0 [2,0,1,3,3,6])) (DF 0) (DF 0) (SB (SW 1351 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15545 0 2 1 3 [1,0,5,6,2,3,4,7,8])) (DG 4 1)) (DG 4 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15478 0 2 1 3 [1,0,5,6,2,3,4,7,8])) (DN (SW 15463 0 2 1 3 [1,0,5,6,2,3,4,7,8]))) (DG 4 0)) (BS 3 (BP 3 (DN (SW 15463 3 0 1 2 [7,8,0,1,4,2,3,6,5])) (DN (SW 16951 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 5919 1 2 3 0 [0,2,3,4,1,6,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1360 0 2 0 0 [2,0,1,3,3,5])) (DF 0) (DF 0) (SB (SW 1055 2 3 0 0 [3,5,6,4,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl185_ok : checkNarSlice certNarTbl 14542 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 12268 3 0 1 2 [7,8,0,1,2,3,4,5]))) (DG 6 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 3378 0 2 1 0 [1,0,4,5,2,3]))) (DG 6 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 15465 3 0 1 2 [7,8,0,1,2,3,6,4,5]))) (DG 6 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 8628 1 0 2 0 [8,2,3,7,0,1,5,4,6])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 0) (SB (SW 1360 0 2 0 0 [2,0,1,3,3,5])) (DF 0) (DF 0) (SB (SW 1351 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1888 1 2 0 0 [0,0,2,3,1,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 15545 3 0 1 2 [7,8,0,1,4,2,3,6,5]))) (DG 4 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15478 0 2 1 3 [1,0,5,6,2,3,4,7,8]))) (DG 4 0)) (BS 3 (BP 3 (DG 4 1) (DN (SW 15463 3 0 1 2 [7,8,0,1,4,2,3,6,5]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 7685 1 0 2 0 [8,4,2,3,7,0,1,5,6])) (DF 4) (DF 4) (DF 6) (DF 6) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 7686 1 3 2 0 [0,2,4,3,8,7,1,5,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1360 0 2 0 0 [2,0,1,3,3,5])) (DF 0) (DF 0) (SB (SW 5136 3 0 2 0 [4,8,7,2,1,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl186_ok : checkNarSlice certNarTbl 14544 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15384 2 0 3 1 [4,6,5,1,0,7,8,3,2])) (DG 8 0)) (DG 6 0)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3378 0 2 1 0 [1,0,4,5,2,3]))) (DG 6 0)) (BS 3 (BP 3 (DN (SW 15464 3 0 1 2 [7,8,0,1,2,3,6,4,5])) (DN (SW 16954 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (DF 0) (SB (SW 1360 0 2 0 0 [2,0,1,3,3,5])) (DF 0) (DF 0) (SB (SW 1351 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1888 1 2 0 0 [0,0,2,3,1,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15385 3 0 2 1 [6,8,7,1,0,4,5,2,3])) (DG 7 0)) (DL 6)) (DG 3 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3378 0 2 1 0 [1,0,4,5,2,3]))) (DL 6)) (BS 3 (BP 3 (DN (SW 15452 3 0 1 2 [6,7,8,0,1,2,3,4,5])) (DN (SW 16956 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1360 0 2 0 0 [2,0,1,3,3,5])) (DF 0) (DF 0) (SB (SW 1351 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1888 1 2 0 0 [0,0,2,3,1,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl187_ok : checkNarSlice certNarTbl 14546 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 15383 2 3 0 1 [6,4,5,8,7,1,0,2,3]))) (DG 3 0)) (DG 2 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15345 2 3 0 1 [6,4,5,8,7,1,0,2,3]))) (DG 3 0)) (BS 3 (BP 3 (DG 3 1) (DN (SW 15505 3 0 2 1 [7,8,1,0,6,4,5,3,2]))) (DG 3 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 4554 0 1 2 0 [7,0,3,2,8,4,5])) (DF 3) (DF 3) (DF 6) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 5214 3 2 0 0 [3,8,2,6,5,4,1,0])) (DF 0) (DF 0) (SB (SW 3898 3 2 0 0 [3,8,2,6,4,1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 5924 1 3 2 0 [0,3,2,7,8,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15383 2 3 0 1 [6,4,5,8,7,1,0,2,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15345 2 3 0 1 [6,4,5,8,7,1,0,2,3])) (DN (SW 15436 2 0 1 3 [4,5,6,1,0,2,3,8,7]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 15505 3 0 2 1 [7,8,1,0,6,4,5,3,2])) (DN (SW 16959 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (SB (SW 5554 2 3 0 0 [2,5,6,4,3,8,1,0])) (DF 0) (DF 0) (SB (SW 4188 2 3 0 0 [2,6,4,3,8,1,0])) (DF 0) (DF 0) (DF 0)) (SB (SW 5925 1 2 3 0 [0,2,3,1,5,4,6,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl188_ok : checkNarSlice certNarTbl 14548 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12268 0 2 1 3 [1,0,4,5,2,3,8,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15347 3 2 0 1 [8,6,7,5,4,1,0,3,2])) (DN (SW 15464 0 2 1 3 [1,0,4,5,2,3,6,8,7]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 15450 3 0 1 2 [6,7,8,0,1,3,2,5,4])) (DN (SW 16960 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 8631 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (SB (SW 1912 2 3 0 0 [2,2,4,5,3,3,8,7])) (DF 0) (DF 0) (SB (SW 1055 2 3 0 0 [2,4,5,3,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 15384 0 3 2 1 [2,1,0,7,8,6,5,3,4]))) (DG 2 0)) (DG 5 0)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 3378 0 3 1 0 [2,0,7,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DG 2 1) (DN (SW 3378 0 3 1 0 [2,0,7,8,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 5447 1 0 2 0 [8,4,3,7,0,2,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (SB (SW 1361 0 3 0 0 [3,0,2,4,7,8])) (DF 0) (DF 0) (SB (SW 2875 0 2 3 0 [3,1,2,5,4,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 3682 2 1 3 0 [1,5,3,4,2,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl189_ok : checkNarSlice certNarTbl 14550 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15383 0 2 3 1 [1,2,0,5,6,7,8,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15345 0 2 3 1 [1,2,0,5,6,7,8,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 5922 1 0 2 0 [8,3,4,7,0,2,1,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 6165 0 1 3 0 [5,1,0,2,3,4,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 5189 0 2 3 0 [3,0,1,2,4,5,7,8])) (DF 0) (DF 0) (SB (SW 3901 0 2 3 0 [3,1,2,4,5,7,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 7689 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 12268 3 2 1 0 [8,7,6,5,4,3,1,0]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 3378 0 2 1 0 [1,0,5,6,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 7706 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (SB (SW 7687 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1361 0 2 0 0 [3,0,1,4,5,6])) (DF 0) (DF 0) (SB (SW 1352 0 2 0 0 [3,0,1,4,5,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 5448 1 2 3 0 [0,3,4,1,6,5,2,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl190_ok : checkNarSlice certNarTbl 14552 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15723 0 2 3 1 [1,2,0,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 3378 0 2 1 0 [1,0,6,7,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 6256 0 1 2 0 [2,0,1,3,5,4,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 5445 1 3 0 0 [7,4,5,3,8,6,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (SB (SW 1361 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (SB (SW 1352 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 5445 1 3 2 0 [0,3,5,4,2,1,7,6])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15385 0 2 3 1 [1,2,0,6,5,8,7,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 3378 2 3 1 0 [6,5,8,7,3,4]))) (DG 2 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 7705 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 7688 1 2 0 0 [7,4,3,8,5,6,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 7688 1 3 0 0 [5,3,4,6,7,8,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1361 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (SB (SW 1352 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl191_ok : checkNarSlice certNarTbl 14554 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 7 0) (DN (SW 16067 0 2 1 3 [1,0,5,6,2,3,4,7,8]))) (DG 4 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 3378 0 2 1 0 [1,0,5,6,2,3]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 6169 0 1 2 0 [7,0,1,2,4,3,8,6])) (DF 4) (DF 4) (DF 7) (DF 7) (DF 4) (DF 4) (DF 4)) (SB (SW 7682 1 0 3 0 [6,3,2,4,5,0,1,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 7682 1 2 3 0 [0,2,3,4,1,6,5,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1361 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (SB (SW 1352 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DN (SW 15545 0 2 1 3 [1,0,5,6,2,3,4,7,8]))) (DG 4 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15478 0 2 1 3 [1,0,5,6,2,3,4,7,8]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 5446 1 0 2 0 [8,4,2,3,7,1,5,6])) (DF 4) (DF 4) (DF 6) (DF 6) (DF 4) (DF 4) (DF 4)) (SB (SW 5446 1 3 0 0 [5,3,4,2,6,7,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 5446 1 2 3 0 [0,2,3,4,1,6,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 5186 0 2 3 0 [2,0,1,3,5,6,4,7])) (DF 0) (DF 0) (SB (SW 5135 0 2 3 0 [2,0,1,3,5,6,4,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl192_ok : checkNarSlice certNarTbl 14556 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16067 0 2 1 3 [1,0,5,6,2,3,4,7,8])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3378 0 2 1 0 [1,0,5,6,2,3])) (DN (SW 3378 0 2 1 0 [1,0,5,6,2,3]))) (DG 4 0))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 7684 1 0 3 0 [6,3,2,4,5,0,1,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 7684 1 2 3 0 [0,2,3,4,1,6,5,8,7])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 1361 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (SB (SW 1352 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15385 3 0 2 1 [6,8,7,1,0,4,5,2,3])) (DG 7 0)) (DL 6))) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3378 0 2 1 0 [1,0,4,5,2,3])) (DN (SW 3378 0 2 1 0 [1,0,4,5,2,3]))) (DL 6))) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (SB (SW 5449 1 0 3 0 [5,3,2,4,0,1,7,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (SB (SW 1361 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (SB (SW 1352 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 5449 1 2 3 0 [0,2,3,1,5,4,7,8])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl193_ok : checkNarSlice certNarTbl 14558 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11512 2 3 1 0 [6,5,3,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3359 1 2 3 0 [3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 7574 2 1 3 0 [1,5,6,0,3,4,2,8,7])) (DF 0) (DF 0) (SB (SW 7574 2 1 3 0 [1,5,6,0,3,4,2,8,7])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1577 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (SB (SW 1131 2 3 0 0 [3,5,6,4,8])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15521 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 4904 2 3 0 0 [4,6,5,8,7,3,1,2])) (DF 0) (DF 0) (SB (SW 880 2 0 0 0 [4,4,5,3,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 921 2 3 0 0 [1,5,6,2,7])) (DF 0) (DF 0) (SB (SW 3293 2 3 1 0 [1,5,6,2,4,3])) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl194_ok : checkNarSlice certNarTbl 14560 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [4,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 2 0 0 [4,3,6,5,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 3642 2 0 3 0 [4,6,5,3,1,2,8])) (DF 0) (DF 0) (SB (SW 880 2 0 0 0 [4,4,5,3,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 1302 2 1 0 0 [1,5,6,0,4,3])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,3,4,1,6])) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11505 2 3 0 1 [6,5,7,0,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15423 1 2 3 0 [3,4,6,5,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 0) (SB (SW 4163 2 3 0 0 [3,6,5,8,7,1,2])) (DF 0) (DF 0) (SB (SW 2449 2 0 3 0 [3,5,0,2,4])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 921 2 3 0 0 [1,5,6,2,7])) (DF 0) (DF 0) (SB (SW 4364 1 2 3 0 [0,3,4,1,5,6,2])) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl195_ok : checkNarSlice certNarTbl 14562 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1)) (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 2 0 0 [8,7,5])) (DG 7 0)) (BP 3 (DN (SW 3363 1 2 0 0 [3,2,6,5,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 4) (SB (SW 4895 2 1 0 0 [8,6,5,4,2,7,1,0])) (DF 4) (DF 4) (SB (SW 880 2 0 0 0 [8,8,5,7,1])) (DF 4) (DF 7) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 1302 2 1 0 0 [1,5,6,0,3,2])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,2,3,1,6])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3643 2 0 3 0 [3,6,5,1,4,8,7])) (DF 0) (DF 0) (SB (SW 880 2 0 0 0 [3,3,5,2,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl196_ok : checkNarSlice certNarTbl 14564 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2066 1 0 3 0 [2,4,7])) (DG 4 1)) (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [8,7,2])) (DG 7 0)) (BP 3 (DN (SW 15360 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 4) (SB (SW 2881 0 1 2 0 [7,0,1,8,4,5])) (DF 4) (DF 4) (SB (SW 980 0 1 0 0 [7,0,8,8,2])) (DF 4) (DF 7) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 4967 2 1 3 0 [1,5,0,3,2,4,8,7])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,2,3,1,5])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2698 2 0 3 0 [3,5,2,1,7,8])) (DF 0) (DF 0) (SB (SW 2856 0 2 3 0 [2,0,1,3,4,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 2 0 0 [3,2,6,5,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 1302 2 1 0 0 [1,5,6,0,3,2])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,2,3,1,6])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 2697 2 0 3 0 [3,6,2,1,8,7])) (DF 0) (DF 0) (SB (SW 2449 3 0 2 0 [4,7,0,1,3])) (DF 0) (DF 0) (DF 0))
]
private theorem sl197_ok : checkNarSlice certNarTbl 14565 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 3 0 0 [4,2,7])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15360 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 7 0)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 3756 2 1 3 0 [1,5,0,3,2,4,7])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,2,3,1,5])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 3640 2 3 0 0 [3,5,6,8,7,2,1])) (DF 0) (DF 0) (SB (SW 2449 3 0 2 0 [4,7,0,1,3])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 7 0)) (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [8,7,2])) (DG 7 0)) (BP 3 (DN (SW 3363 1 2 0 0 [3,2,5,4,0,1])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (SB (SW 5207 0 1 2 0 [7,0,1,8,2,3,4,6])) (DF 6) (DF 6) (SB (SW 980 0 1 0 0 [7,0,8,8,2])) (DF 6) (DF 7) (DF 6)) (DF 0) (SB (SW 2698 2 0 3 0 [3,5,2,1,7,8])) (DF 0) (DF 0) (SB (SW 880 2 0 0 0 [3,3,4,2,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 1302 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,2,3,1,5])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl198_ok : checkNarSlice certNarTbl 14567 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 6 0)) (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [7,6,2])) (DG 6 0)) (BP 3 (DN (SW 3363 1 2 0 0 [3,2,5,4,0,1])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (SB (SW 4894 2 1 0 0 [8,5,4,7,3,2,1,0])) (DF 6) (DF 6) (SB (SW 980 0 1 0 0 [6,0,7,7,2])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2698 2 0 3 0 [3,5,2,1,6,7])) (DF 0) (DF 0) (SB (SW 880 2 0 0 0 [3,3,4,2,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 1302 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,2,3,1,5])) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [3,2,4])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3363 1 2 0 0 [3,2,5,4,0,1])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 2697 2 0 3 0 [3,5,2,1,8,6])) (DF 0) (DF 0) (SB (SW 880 2 0 0 0 [3,3,4,2,1])) (DF 0) (DF 0) (DF 0)) (SB (SW 1302 2 1 0 0 [1,4,5,0,3,2])) (DF 0) (DF 0) (SB (SW 1193 1 2 0 0 [0,0,2,3,1,5])) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl199_ok : checkNarSlice certNarTbl 14569 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 2 0 0 [8,7,4])) (DG 3 1)) (BP 3 (DN (SW 11444 2 3 0 1 [6,4,5,0])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 2 0 0 [8,7,4])) (DG 7 0)) (BP 3 (DN (SW 15360 2 1 3 0 [5,6,4,2,3,8,7,1,0])) (DG 7 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 3) (SB (SW 3641 2 0 1 0 [8,6,4,7,1,0,3])) (DF 3) (DF 3) (SB (SW 880 2 0 0 0 [8,8,4,7,1])) (DF 3) (DF 7) (DF 3)) (DF 0) (SB (SW 3643 2 0 3 0 [2,5,4,1,3,8,7])) (DF 0) (DF 0) (SB (SW 3050 2 0 3 0 [2,4,1,0,3,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 6896 2 1 3 0 [1,4,5,6,0,2,3,8,7])) (DF 0) (DF 0) (SB (SW 5744 1 3 2 0 [0,3,2,7,1,5,6,4])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl200_ok : checkNarSlice certNarTbl 14571 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3418 1 2 3 0 [2,3,4,5,7,8])) (DG 3 1)) (BP 3 (DN (SW 11433 3 2 0 1 [8,6,7,0])) (DG 3 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3370 1 2 3 0 [2,3,4,5,7,8])) (DG 6 0)) (BP 3 (DN (SW 3359 1 2 3 0 [2,3,4,5,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 6915 2 1 3 0 [1,4,5,0,2,3,8,7,6])) (DF 0) (DF 0) (SB (SW 7699 2 1 3 0 [1,4,5,0,2,3,8,7,6])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 3636 2 3 0 0 [2,4,5,3,7,6,1])) (DF 0) (DF 0) (SB (SW 1539 3 2 0 0 [3,3,7,8,2,5])) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 1728 1 2 0 0 [7,7,3,2,8,4,5])) (DF 3) (DF 3) (SB (SW 1539 1 2 0 0 [7,7,3,2,8,4])) (DF 3) (DF 6) (DF 3)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11444 2 3 0 1 [6,4,5,0])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15360 2 1 3 0 [5,6,4,2,3,8,7,1,0])) (DG 7 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (SB (SW 2693 2 3 0 0 [2,5,6,4,7,1])) (DF 0) (DF 0) (SB (SW 1131 2 3 0 0 [2,5,6,3,8])) (DF 0) (DF 0) (DF 0)) (SB (SW 4939 2 1 3 0 [1,4,5,6,0,2,3,7])) (DF 0) (DF 0) (SB (SW 5746 1 2 3 0 [0,2,3,1,5,4,6,7])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl201_ok : checkNarSlice certNarTbl 14572 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11444 3 2 0 1 [8,6,7,0])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3359 1 2 3 0 [2,3,4,5,7,8])) (DG 6 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (DL 0))) (SB (SW 6916 2 1 3 0 [1,4,5,0,2,3,8,7,6])) (DF 0) (DF 0) (SB (SW 7700 2 1 3 0 [1,4,5,0,2,3,8,7,6])) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 1577 2 3 0 0 [2,4,5,3,8,7])) (DF 0) (DF 0) (SB (SW 1131 2 3 0 0 [2,4,5,3,8])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl202_ok : checkNarSlice certNarTbl 14574 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2201 0 1 2 0 [0,1,2,4])) (DG 3 1)) (DG 7 1)) (DG 2 1)) (DG 4 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2066 1 0 2 0 [1,2,4])) (DG 3 1)) (BP 3 (DN (SW 2020 1 3 0 0 [3,1,7])) (DG 3 1))) (DG 2 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 1 2 0 0 [2,1,4])) (DG 3 1)) (BP 3 (DN (SW 2020 1 2 0 0 [2,1,4])) (DG 3 1))) (DG 2 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2020 2 1 0 0 [5,4,1])) (DG 6 1)) (BP 3 (DN (SW 2020 2 1 0 0 [5,4,1])) (DG 6 1))) (DG 4 0)) (BP 2 (BS 3 (BP 3 (DN (SW 2020 3 1 0 0 [8,7,1])) (DG 7 0)) (BP 3 (DN (SW 15356 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 7 0))) (DG 4 0))) (DG 0 1)))) (DL 0))) (DF 0) (SB (SW 5439 0 2 3 0 [1,2,4,5,6,3,7,8])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DL 2) (DG 4 1)) (BS 2 (DL 2) (BP 2 (BS 3 (DL 3) (BP 3 (DN (SW 506 2 0 0 0 [5,4,0])) (DR 3))) (DR 2)))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 7675 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DF 0) (DF 0) (SB (SW 8200 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (SB (SW 2767 1 2 3 0 [0,1,2,3,4,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 2884 0 1 2 0 [7,0,8,3,4,6])) (DF 3) (DF 3) (SB (SW 980 0 1 0 0 [7,0,8,8,1])) (DF 3) (DF 7) (DF 3)) (DF 2) (SB (SW 2882 0 1 3 0 [4,0,5,2,6,7])) (DF 2) (DF 2) (SB (SW 980 0 1 0 0 [4,0,5,5,1])) (DF 2) (DF 4) (DF 2))
]
private theorem sl203_ok : checkNarSlice certNarTbl 14575 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2202 0 1 3 0 [0,3,7,8])) (DG 3 1)) (DG 7 1)) (DG 2 1)) (DG 4 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2066 1 0 2 0 [1,2,4])) (DG 3 1)) (BP 3 (DN (SW 2066 1 0 2 0 [1,2,4])) (DG 3 1))) (DG 2 1)) (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 3 1)) (BP 3 (DG 6 1) (DG 3 1))) (DG 2 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (BP 3 (DG 3 1) (DG 3 1))) (DG 4 0)) (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (BP 3 (DG 3 1) (DG 3 1))) (DG 4 0))) (DG 0 1)))) (DL 0))) (SB (SW 4107 1 2 3 0 [0,2,3,4,6,8,7])) (DF 0) (DF 0) (DF 7) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 219 1 3 0 0 [1,8])) (DG 3 1)) (BP 3 (DG 7 0) (DG 3 1))) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (TR (FR 0 (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 257 1 0 0 0 [8,7,0])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 0 1)) (DL 8))) (DL 0))) (DF 7) (DF 0) (DF 0) (DF 7) (DF 7) (DF 0) (DF 0) (DF 0))) (DF 3) (DF 3) (SB (SW 582 0 1 0 0 [7,0,8,8])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 6) (DF 2) (DF 2) (SB (SW 980 0 1 0 0 [4,0,5,5,1])) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0))
]
private theorem sl204_ok : checkNarSlice certNarTbl 14576 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14102 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18987 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6706 0 1 2 0 [8,2,0,1,3,5,4,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4957 0 1 2 0 [8,2,0,1,3,5,4,7])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 6704 0 3 1 0 [6,1,2,0,7,8,3,5,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4290 3 0 1 0 [7,8,1,0,5,3,4])) (DG 2 1)) (DG 5 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 6))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6702 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7696 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 4))) (DL 3))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 6437 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (SB (SW 392 1 2 0 0 [0,4,6])) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl205_ok : checkNarSlice certNarTbl 14577 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14103 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18986 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8009 1 0 2 0 [8,5,3,4,0,2,1,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 1 0 0 0 [8,5,3,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (DL 8))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8008 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 722 1 0 0 0 [6,4,3,1])) (DG 2 1)) (DG 5 0)) (DG 0 1)) (DL 6))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6705 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3747 0 2 3 0 [3,0,1,4,6,7,5])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 4))) (DL 3))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 4724 1 2 3 0 [0,3,4,5,1,6,2,8])) (DF 0) (DF 0) (SB (SW 392 2 1 0 0 [1,6,3])) (SB (SW 4960 1 2 3 0 [0,3,4,5,1,6,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl206_ok : checkNarSlice certNarTbl 14578 sl206 = true := rfl

private def sl207 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14104 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19017 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DG 2 1)) (DG 6 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6703 0 1 2 0 [7,2,0,1,8,3,4,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3135 1 2 0 0 [8,4,3,6,5,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (DL 8))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 6703 0 3 1 0 [5,1,2,0,6,7,8,3,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3135 3 1 0 0 [6,8,7,4,3,1])) (DG 2 1)) (DL 6)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (DL 5))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6703 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3135 2 3 0 0 [4,6,5,8,7,0])) (DG 2 1)) (DG 6 0)) (DG 1 1)) (DL 4))) (DL 3))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 6444 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (SB (SW 392 1 2 0 0 [0,4,5])) (SB (SW 688 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl207_ok : checkNarSlice certNarTbl 14579 sl207 = true := rfl

private def sl208 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14120 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14126 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DN (SW 14112 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14118 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14302 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 19075 1 2 3 0 [3,4,5,6,7,8,0,1,2])))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 392 1 2 0 0 [7,3,6])) (SB (SW 688 1 2 0 0 [7,4,3,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 1 2 0 0 [7,4,3,8,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 4) (SB (SW 1483 1 2 0 0 [7,4,3,8,5,6])) (DF 2)) (SB (SW 7161 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 2) (SB (SW 7161 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1759 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1759 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl208_ok : checkNarSlice certNarTbl 14580 sl208 = true := rfl

private def sl209 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14125 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14117 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19016 1 2 0 3 [4,3,5,0,1,2,7,8,6])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 409 1 2 0 0 [7,4,8])) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1921 0 1 0 0 [6,6,2,0,7,7,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1002 1 0 0 0 [7,7,3,6,2])) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 4603 3 0 1 0 [8,6,7,2,1,0,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1763 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 2) (SB (SW 924 1 3 0 0 [0,3,5,2,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl209_ok : checkNarSlice certNarTbl 14581 sl209 = true := rfl

private def sl210 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14126 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14118 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19075 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 409 1 2 0 0 [7,3,8])) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1770 1 2 0 0 [7,7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1770 1 2 0 0 [7,7,4,3,8,5,6])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (SB (SW 3992 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 2) (SB (SW 4081 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1459 3 1 0 0 [6,8,7,5,4,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1459 3 2 0 0 [4,7,8,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl210_ok : checkNarSlice certNarTbl 14582 sl210 = true := rfl

private def sl211 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 14121 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DG 2 1) (DN (SW 14113 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17242 3 1 2 0 [7,8,6,5,4,3,2,0,1])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 833 0 1 0 0 [6,2,0,7,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9515 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1764 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl211_ok : checkNarSlice certNarTbl 14583 sl211 = true := rfl

private def sl212 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 14122 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DG 2 1) (DN (SW 14114 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17294 3 1 2 0 [7,8,4,3,6,5,2,0,1])))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 1 2 0 0 [7,4,3,8,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 3993 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 2) (SB (SW 4082 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1782 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1782 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl212_ok : checkNarSlice certNarTbl 14584 sl212 = true := rfl

private def sl213 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14123 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14115 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19013 1 2 0 3 [4,3,5,0,1,2,7,8,6])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 1918 1 0 0 0 [7,7,5,3,6,6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1775 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9516 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1765 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 2) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl213_ok : checkNarSlice certNarTbl 14585 sl213 = true := rfl

private def sl214 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14124 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14116 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19067 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 1483 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1571 1 2 0 0 [7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 2) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1783 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl214_ok : checkNarSlice certNarTbl 14586 sl214 = true := rfl

private def sl215 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14131 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19006 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4269 1 0 3 0 [5,3,2,4,1,8,7])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 722 1 0 0 0 [5,3,2,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DL 5))) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (SB (SW 392 1 2 0 0 [8,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 462 3 1 0 0 [7,8,4])) (DF 0) (DF 0) (DF 7) (SB (SW 2772 1 3 2 0 [0,2,4,3,7,5])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1367 3 2 0 0 [4,4,8,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl215_ok : checkNarSlice certNarTbl 14587 sl215 = true := rfl

private def sl216 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14132 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19008 1 2 3 0 [3,4,2,5,7,8,6,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 722 1 3 0 0 [5,3,4,8])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 722 1 0 0 0 [5,3,2,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DL 5))) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3703 0 3 2 0 [2,4,6,7,8,3,5])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 688 3 0 0 0 [4,7,6,0])) (DR 4)) (DL 4)) (DG 1 1)) (DL 3))) (DL 2))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 462 3 1 0 0 [6,7,4])) (DF 0) (DF 0) (DF 6) (SB (SW 2772 1 3 2 0 [0,2,4,3,6,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 392 2 1 0 0 [8,5,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))
]
private theorem sl216_ok : checkNarSlice certNarTbl 14588 sl216 = true := rfl

private def sl217 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 14127 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 17082 3 1 0 2 [8,7,4,2,3,0,1,6,5]))) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 688 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4733 0 1 2 0 [7,0,8,2,4,3,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 4153 3 0 2 0 [4,7,0,1,3,6,5]))) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 607 0 3 0 0 [2,0,4,7]))) (DL 4)) (DG 1 1)) (DL 3))) (DL 2))) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 82 0 0 0 0 [6,2,0])) (DG 1 1)) (DG 1 0)) (DR 6)) (DL 2)))) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1002 3 1 0 0 [6,6,8,5,3])) (DF 1) (DF 1) (DF 1)) (SB (SW 329 1 3 0 0 [0,4,7])) (DF 0) (DF 0) (DF 7) (SB (SW 2774 1 3 2 0 [0,2,4,3,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl217_ok : checkNarSlice certNarTbl 14589 sl217 = true := rfl

private def sl218 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 14128 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 17051 3 1 2 0 [7,8,6,4,3,2,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 4267 1 0 3 0 [5,3,2,4,1,6,8]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 722 1 0 0 0 [5,3,2,1]))) (DG 4 0)) (DG 0 1)) (DL 5))) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (SB (SW 3661 0 1 2 0 [6,0,7,4,3,8,5])) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 1 2 0 0 [7,4,3,8,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DR 6)) (DL 6))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 237 0 1 0 0 [6,1,5])) (DG 0 1)) (DG 0 0)) (DR 6)) (DL 6)))) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 329 1 3 0 0 [0,4,6])) (DF 0) (DF 0) (DF 6) (SB (SW 2774 1 3 2 0 [0,2,4,3,7,6])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1002 3 2 0 0 [4,4,8,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl218_ok : checkNarSlice certNarTbl 14590 sl218 = true := rfl

private def sl219 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14129 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18985 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6789 0 1 2 0 [7,0,1,8,2,4,3,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3124 1 2 0 0 [8,4,3,2,6,0])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (DL 8))) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8010 1 0 3 0 [5,3,2,4,0,1,6,8,7])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 722 1 0 0 0 [5,3,2,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DL 5))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6712 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 722 3 0 0 0 [4,8,7,0])) (DR 4)) (DL 4)) (DG 1 1)) (DL 3))) (DL 2))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 4725 1 2 3 0 [0,2,3,4,1,5,8,7])) (DF 0) (DF 0) (SB (SW 392 1 3 0 0 [0,4,7])) (SB (SW 688 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl219_ok : checkNarSlice certNarTbl 14591 sl219 = true := rfl

private def sl220 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14130 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18984 1 3 2 0 [4,3,2,7,8,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8011 1 0 3 0 [5,3,2,4,0,1,7,6,8])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 722 1 0 0 0 [5,3,2,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DL 5))) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6788 0 1 2 0 [6,0,1,7,2,4,3,8,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3123 1 2 0 0 [7,4,3,2,8,0])) (DG 1 1)) (DG 3 0)) (DG 0 1)) (DL 7))) (DL 6))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6713 0 2 3 0 [2,0,1,3,5,4,6,8,7])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 722 3 0 0 0 [4,7,6,0])) (DR 4)) (DL 4)) (DG 1 1)) (DL 3))) (DL 2))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0)) (SB (SW 4725 1 2 3 0 [0,2,3,4,1,5,7,6])) (DF 0) (DF 0) (SB (SW 392 1 3 0 0 [0,4,6])) (SB (SW 688 1 3 0 0 [0,2,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl220_ok : checkNarSlice certNarTbl 14592 sl220 = true := rfl

private def st_14593 : NState := [(NF [0,1,0] [[],[2]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [0,3,0] [[0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[0]] [] [] 1 7),(NF [3,1,3] [[],[2,0]] [] [] 1 7),(NF [3,2,3] [[0],[0]] [] [] 1 7)]
private def t9 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14238 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (BP 3 (DN (SW 14170 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14176 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14170 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14176 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DN (SW 14162 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14168 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14168 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DN (SW 14229 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14360 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DN (SW 14410 2 1 3 0 [5,6,3,4,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 14410 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 19417 1 2 3 0 [3,4,5,6,7,8,0,1,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DN (SW 2601 2 1 3 0 [5,6,3,4,7])))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (SB (SW 1390 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 1336 1 2 0 0 [7,7,4,3,8,5])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 4) (SB (SW 1759 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2))
private theorem t9_ok : checkNarTree certNarTbl st_14593 7 t9 = true := rfl
private def t8 : NarTree := FR 2 t9 (DF 6) (SB (SW 1390 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1336 1 3 0 0 [5,5,3,4,6,7])) (DR 6))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [5,6,4])) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 2))) (DF 3) (SB (SW 1759 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1)
private theorem t8_ok : checkNarTree certNarTbl st_14593 3 t8 = true := checkNarTree_freeze_fast_of rfl t9_ok rfl
private def t7 : NarTree := FR 0 t8 (SB (SW 7125 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 7125 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0)
private theorem t7_ok : checkNarTree certNarTbl st_14593 2 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private def t6 : NarTree := FR 1 t7 (DF 0) (SB (SW 756 2 3 0 0 [3,5,6,4])) (DF 0) (DF 0) (SB (SW 1551 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0)
private theorem t6_ok : checkNarTree certNarTbl st_14593 0 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private theorem st_14593_ok : ∃ st tr, certNarTbl.get 14593 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14593) (tr := t6) rfl (checkNarRoot_of rfl t6_ok)

private def sl221 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (BS 3 (DG 8 1) (BP 3 (DG 8 0) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14175 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14167 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 8 1) (BP 3 (DN (SW 14228 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19183 1 0 2 3 [3,4,5,0,1,2,7,6,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19188 1 0 3 2 [3,5,4,0,2,1,7,6,8])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 12051 1 0 3 2 [3,5,4,2,1,6,8])) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 1921 0 1 0 0 [6,6,2,0,7,7,3,5])) (DN (SW 1921 0 1 0 0 [6,6,2,0,7,7,3,5])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 1002 1 0 0 0 [7,7,3,6,2])) (DN (SW 1002 1 0 0 0 [7,7,3,6,2])))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 8) (SB (SW 9455 3 0 1 0 [8,6,7,2,1,0,5,3,4])) (DF 1) (DF 1) (DF 8) (DF 4) (SB (SW 4603 3 0 1 0 [8,6,7,2,1,0,4])) (DF 1)) (DF 0) (SB (SW 757 2 3 0 0 [4,5,8,7])) (DF 0) (DF 0) (SB (SW 1763 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 3 0 0 [0,3,5,2,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl221_ok : checkNarSlice certNarTbl 14594 sl221 = true := rfl

private def sl222 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DG 2 1)) (BP 3 (DG 6 1) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14176 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14168 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14229 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14410 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19417 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 2 1 3 0 [5,6,3,4,7])) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 1766 1 2 0 0 [7,7,4,3,8,5,6])) (DN (SW 792 1 2 0 0 [4,3,5,6])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 1766 1 2 0 0 [7,7,4,3,8,5,6])) (DN (SW 792 1 2 0 0 [4,3,5,6])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (SB (SW 4795 3 1 2 0 [2,7,8,0,4,3,6,5])) (DF 0) (DF 0) (DF 1) (SB (SW 7166 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 924 1 3 0 0 [5,3,4,6,7])) (DF 1) (DF 1) (DF 6) (DF 3) (SB (SW 1459 3 1 0 0 [6,8,7,5,4,3])) (DF 1)) (DF 0) (SB (SW 757 2 3 0 0 [3,4,8,7])) (DF 0) (DF 0) (SB (SW 1429 3 2 0 0 [4,7,8,3,6,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl222_ok : checkNarSlice certNarTbl 14595 sl222 = true := rfl

private def sl223 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (BP 3 (DG 2 1) (DG 8 0))) (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DG 8 0)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 14171 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DG 2 1) (DN (SW 14163 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 14184 0 1 3 2 [0,2,1,3,5,4,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17326 3 1 0 2 [7,6,8,5,3,4,2,0,1])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17336 3 1 0 2 [7,6,8,5,3,4,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 833 0 1 0 0 [6,2,0,7,3])) (DR 8))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 8) (DF 8) (DF 1) (DF 1) (DF 8) (DF 4) (SB (SW 9515 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1764 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl223_ok : checkNarSlice certNarTbl 14596 sl223 = true := rfl

private def sl224 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 6 1)) (BP 3 (DG 2 1) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 14172 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DG 2 1) (DN (SW 14164 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 14186 0 1 3 2 [0,2,1,4,3,7,8,5,6])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 14375 2 1 3 0 [5,6,3,4,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17392 3 1 2 0 [7,8,4,3,6,5,2,0,1])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 1336 1 2 0 0 [7,7,4,3,8,5])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 5316 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 4083 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 8) (DF 1) (DF 1) (DF 6) (DF 3) (SB (SW 1782 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1552 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl224_ok : checkNarSlice certNarTbl 14597 sl224 = true := rfl

private def sl225 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14241 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14202 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (BS 3 (DG 8 1) (BP 3 (DN (SW 14214 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14173 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14165 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 8 1) (BP 3 (DN (SW 14198 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19112 3 1 0 2 [7,6,8,5,3,4,2,0,1])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19117 3 1 0 2 [7,6,8,5,3,4,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 9591 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 4) (SB (SW 9516 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1)) (DF 2) (SB (SW 1918 1 0 0 0 [7,7,5,3,6,6,0,2])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1775 1 0 0 0 [7,7,5,3,6,0,2])) (DR 8)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6))) (DF 8) (DF 8) (DF 1) (DF 1) (DF 8) (DF 4) (DF 8) (DF 1))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1765 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl225_ok : checkNarSlice certNarTbl 14598 sl225 = true := rfl

private def st_14599 : NState := [(NF [0,1,0] [[],[2]] [] [] 7 7),(NF [0,2,0] [[0],[]] [] [] 7 7),(NF [0,3,0] [[0],[2]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t11 : NarTree := (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14242 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14204 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14216 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14174 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14166 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14200 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14401 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19149 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 1759 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1771 1 2 0 0 [7,7,4,3,8,5,6])) (DG 6 0)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 8) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1337 1 3 0 0 [5,5,3,4,6,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [5,6,4])) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 3) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1)) (SB (SW 6638 2 1 3 0 [1,5,6,0,3,4,2,8,7])) (DF 0) (DF 0) (DF 1) (SB (SW 4793 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0) (DF 0) (DF 0))
private theorem t11_ok : checkNarTree certNarTbl st_14599 2 t11 = true := rfl
private def t10 : NarTree := FR 1 t11 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1553 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0)
private theorem t10_ok : checkNarTree certNarTbl st_14599 0 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private theorem st_14599_ok : ∃ st tr, certNarTbl.get 14599 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14599) (tr := t10) rfl (checkNarRoot_of rfl t10_ok)

private def sl226 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 0) (BP 3 (DG 8 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 8 0) (BP 3 (DN (SW 14228 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19188 1 0 2 3 [3,4,5,0,1,2,7,6,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12051 1 0 2 3 [3,4,5,1,2,6,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 1 1)) (BP 2 (DN (SW 792 1 2 0 0 [5,4,7,8])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 2 0 0 [5,4,7,8])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 5 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 8) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 8) (BP 3 (DN (SW 1921 0 1 0 0 [6,6,1,0,7,7,3,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 1002 1 0 0 0 [7,7,3,6,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2))) (DF 1)) (DF 0) (SB (SW 772 2 3 0 0 [4,7,8,5])) (DF 0) (DF 0) (SB (SW 1763 0 2 0 0 [3,3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl226_ok : checkNarSlice certNarTbl 14600 sl226 = true := rfl

private def sl227 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 6 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 14229 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19417 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2601 2 1 3 0 [5,6,3,4,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 792 1 2 0 0 [4,3,5,6])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 792 1 2 0 0 [4,3,5,6])) (DG 1 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 792 1 3 0 0 [3,4,7,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 792 1 3 0 0 [3,4,7,8])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 6) (DF 2) (DF 6) (DF 2))) (DF 1)) (SB (SW 3982 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 4056 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 772 2 3 0 0 [3,5,6,4])) (DF 0) (DF 0) (SB (SW 704 2 3 0 0 [3,5,6,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl227_ok : checkNarSlice certNarTbl 14601 sl227 = true := rfl

private def sl228 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 14230 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19564 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17216 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 3885 0 1 2 0 [6,0,1,7,8,4,5])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3162 1 0 2 0 [7,6,1,8,4,5])) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 3181 0 2 1 0 [6,1,8,5,4,7])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 5) (BP 3 (DN (SW 3885 0 1 3 0 [3,0,2,4,5,7,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 3162 1 0 3 0 [4,3,2,5,7,8])) (DG 2 1))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 3181 0 3 1 0 [3,2,5,8,7,4])) (DG 2 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2))) (DF 1)) (DF 0) (SB (SW 4623 2 0 3 0 [4,3,5,1,0,2,7])) (DF 0) (DF 0) (SB (SW 3318 2 0 3 0 [4,3,5,1,0,7])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 0) (DF 0) (DF 1) (SB (SW 1120 2 3 0 0 [1,3,5,2,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl228_ok : checkNarSlice certNarTbl 14602 sl228 = true := rfl

private def sl229 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 0) (BP 3 (DG 2 1) (DG 8 1))) (DG 1 1)) (BP 2 (BS 3 (DG 8 0) (BP 3 (DG 2 1) (DN (SW 14185 0 1 3 2 [0,2,1,3,5,4,6,7,8])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 19184 1 0 3 2 [3,5,4,0,2,1,7,6,8])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 8) (BP 3 (DG 2 1) (DN (SW 1921 0 1 0 0 [6,6,1,0,7,7,3,4])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 1002 1 0 0 0 [7,7,3,6,1])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [4,7,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl229_ok : checkNarSlice certNarTbl 14603 sl229 = true := rfl

private def sl230 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DG 8 0))) (DG 1 1)) (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 2 1) (DN (SW 14184 0 1 3 2 [0,2,1,3,5,4,6,7,8])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17336 3 1 0 2 [7,6,8,5,3,4,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DG 8 0)) (BP 3 (DG 2 1) (DN (SW 786 3 1 0 0 [8,7,5,4])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 786 3 1 0 0 [8,7,5,4])))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1764 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl230_ok : checkNarSlice certNarTbl 14604 sl230 = true := rfl

private def sl231 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 14186 0 1 3 2 [0,2,1,4,3,7,8,5,6])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17392 3 1 2 0 [7,8,4,3,6,5,2,0,1])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 4 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [5,4,8])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 373 1 3 0 0 [5,4,8])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (SB (SW 3995 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 4085 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 337 2 3 0 0 [3,5,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl231_ok : checkNarSlice certNarTbl 14605 sl231 = true := rfl

private def sl232 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DG 5 1))) (DG 1 1)) (BP 2 (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 14187 0 1 3 2 [0,2,1,6,7,8,3,4,5])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17339 3 1 0 2 [7,6,8,2,0,1,5,4,3])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 5) (BP 3 (DG 2 1) (DN (SW 718 3 1 0 0 [5,8,7,4])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 718 3 1 0 0 [5,8,7,4])))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 7 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 2554 2 0 3 0 [4,3,5,0,6])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl232_ok : checkNarSlice certNarTbl 14606 sl232 = true := rfl

private def sl233 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 0) (BP 3 (DN (SW 14215 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 8 0) (BP 3 (DN (SW 14199 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19186 1 0 3 2 [3,5,4,0,2,1,7,6,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 8) (BP 3 (DN (SW 1921 0 1 0 0 [6,6,1,0,7,7,3,4])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 1002 1 0 0 0 [7,7,3,6,1])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 4603 2 0 1 0 [8,6,7,1,2,0,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1763 0 2 0 0 [3,3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (SB (SW 2310 1 2 3 0 [0,3,1,7,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl233_ok : checkNarSlice certNarTbl 14607 sl233 = true := rfl

private def sl234 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 14214 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 14198 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19117 3 1 0 2 [7,6,8,5,3,4,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 9513 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 6259 1 0 3 0 [4,3,5,0,1,2,7,6])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 4 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 2) (SB (SW 1918 1 0 0 0 [7,7,5,3,6,6,0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1765 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl234_ok : checkNarSlice certNarTbl 14608 sl234 = true := rfl

private def sl235 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 14216 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 6 0) (BP 3 (DN (SW 14200 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19149 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 6) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1754 1 3 0 0 [5,5,3,4,6,7,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 1754 1 3 0 0 [5,5,3,4,6,7,8])) (DG 2 1))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (SB (SW 4796 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0) (DF 0) (DF 1) (SB (SW 4797 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1459 2 1 0 0 [8,6,5,7,3,4])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [5,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl235_ok : checkNarSlice certNarTbl 14609 sl235 = true := rfl

private def sl236 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 14217 0 1 3 2 [0,2,1,6,7,8,3,4,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 14201 0 1 3 2 [0,2,1,6,7,8,3,4,5])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19120 3 1 0 2 [7,6,8,2,0,1,5,4,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 7 0) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 5) (BP 3 (DN (SW 1764 0 3 0 0 [3,3,1,2,5,6,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 3161 1 0 3 0 [4,3,1,2,7,6])) (DG 2 1))) (DG 0 1)) (BP 1 (BS 3 (DG 2 0) (BP 3 (DG 7 0) (DG 2 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 473 2 3 0 0 [4,5,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1763 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl236_ok : checkNarSlice certNarTbl 14610 sl236 = true := rfl

private def sl237 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14257 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14233 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 19015 3 1 0 2 [7,6,8,2,3,0,1,5,4])) (DG 6 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 7 0) (DG 6 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (DL 5) (DG 0 0)) (DG 1 0))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1921 0 1 0 0 [4,4,1,0,5,5,2,3])) (DG 6 0)) (DG 6 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1002 1 0 0 0 [5,5,2,4,1])) (DG 6 0)) (DG 7 1)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 5301 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1763 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl237_ok : checkNarSlice certNarTbl 14611 sl237 = true := rfl

private def sl238 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 14258 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 14234 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 19119 3 1 0 2 [7,6,8,2,3,0,1,5,4])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 7 0) (DG 6 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (BP 3 (DN (SW 1921 0 1 0 0 [4,4,1,0,5,5,2,3])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 6 1) (BP 3 (DN (SW 1002 1 0 0 0 [5,5,2,4,1])) (DG 6 0))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 6) (SB (SW 5301 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1763 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl238_ok : checkNarSlice certNarTbl 14612 sl238 = true := rfl

private def sl239 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (DG 6 1)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14235 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 19191 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17211 3 1 0 2 [7,6,8,2,3,0,1,5,4])) (DG 6 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1921 0 1 0 0 [4,4,1,0,5,5,2,3])) (DG 6 0)) (DG 6 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1002 1 0 0 0 [5,5,2,4,1])) (DG 6 0)) (DG 7 1)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 7) (DF 7) (DF 6) (DF 8) (DF 6) (DF 7) (DF 7)) (DF 0) (SB (SW 988 0 2 0 0 [2,0,1,3,4])) (DF 0) (DF 0) (SB (SW 471 3 2 0 0 [7,8,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl239_ok : checkNarSlice certNarTbl 14613 sl239 = true := rfl

private def sl240 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 8 0) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (DG 8 1) (BP 3 (DN (SW 14236 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 19192 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17218 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (BP 3 (DN (SW 1921 0 1 0 0 [4,4,1,0,5,5,2,3])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 6 1) (BP 3 (DN (SW 1002 1 0 0 0 [5,5,2,4,1])) (DG 6 0))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (SB (SW 7139 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6)) (DF 0) (SB (SW 988 0 2 0 0 [2,0,1,3,4])) (DF 0) (DF 0) (SB (SW 1763 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl240_ok : checkNarSlice certNarTbl 14614 sl240 = true := rfl

private def sl241 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (DG 6 1)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 14231 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 17080 3 1 0 2 [7,6,8,2,3,0,1,5,4]))) (DG 7 1)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 7 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DN (SW 1921 0 1 0 0 [4,4,1,0,5,5,2,3]))) (DG 6 1)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DN (SW 1002 1 0 0 0 [5,5,2,4,1]))) (DG 7 1)) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (SB (SW 7139 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1763 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (SB (SW 924 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl241_ok : checkNarSlice certNarTbl 14615 sl241 = true := rfl

private def sl242 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 6 0) (DG 8 0))) (DG 1 1)) (BP 2 (BS 3 (DG 8 1) (BP 3 (DG 6 0) (DN (SW 14232 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 17338 3 1 0 2 [7,6,8,2,3,0,1,5,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DG 7 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 8) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (BP 3 (DG 6 0) (DN (SW 1921 0 1 0 0 [4,4,1,0,5,5,2,3])))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 1002 1 0 0 0 [5,5,2,4,1])))) (DG 0 1)) (BP 1 (DG 3 0) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1)) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1763 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DG 2 1) (DG 8 1)))) (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DG 2 1) (DN (SW 14177 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17327 2 1 0 3 [7,6,8,4,3,5,1,0,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1764 0 2 0 0 [3,3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl242_ok : checkNarSlice certNarTbl 14616 sl242 = true := rfl

private def sl243 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DG 6 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DG 2 1) (DN (SW 14178 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17374 2 1 3 0 [5,6,3,4,8,7,1,0,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 3996 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 4086 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1127 2 3 0 0 [3,5,6,4,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DG 5 1)))) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DG 2 1) (DN (SW 14179 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 12438 2 1 0 3 [4,3,5,1,0,2,8,6])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 9522 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl243_ok : checkNarSlice certNarTbl 14618 sl243 = true := rfl

private def sl244 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DN (SW 14207 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 8 0) (BP 3 (DN (SW 14180 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 17332 2 1 0 3 [7,6,8,4,3,5,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 8) (BP 3 (DN (SW 833 0 1 0 0 [6,1,0,7,3])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (SB (SW 9515 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1764 0 2 0 0 [3,3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl244_ok : checkNarSlice certNarTbl 14620 sl244 = true := rfl

private def sl245 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DN (SW 14206 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DN (SW 14181 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 19113 3 1 0 2 [7,6,8,5,3,4,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 9591 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 2) (SB (SW 1918 1 0 0 0 [7,7,5,3,6,6,0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1765 0 3 0 0 [3,3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl245_ok : checkNarSlice certNarTbl 14621 sl245 = true := rfl

private def sl246 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 14208 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 6 0) (BP 3 (DN (SW 14182 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 17384 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1337 1 3 0 0 [5,5,3,4,6,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (SB (SW 5317 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 4087 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1782 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl246_ok : checkNarSlice certNarTbl 14622 sl246 = true := rfl

private def sl247 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 14209 0 1 3 2 [0,2,1,6,7,8,3,4,5])) (DG 2 1)))) (BP 2 (DG 1 1) (BS 3 (DG 5 0) (BP 3 (DN (SW 14183 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 17335 2 1 0 3 [4,3,5,1,0,2,8,7,6])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 4 0))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DL 5) (BP 3 (DN (SW 1168 0 3 0 0 [3,1,2,5,5,6])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 4620 0 2 3 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1764 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DG 8 0) (DG 6 0)))) (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DN (SW 14193 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 17343 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (SB (SW 5302 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 2554 3 0 2 0 [7,6,8,0,4])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl247_ok : checkNarSlice certNarTbl 14623 sl247 = true := rfl

private def sl248 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14248 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14190 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 17340 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 833 0 1 0 0 [4,1,0,5,2])) (DG 6 0)) (DG 6 1)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 5302 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1764 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl248_ok : checkNarSlice certNarTbl 14625 sl248 = true := rfl

private def sl249 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DN (SW 14249 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))) (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DN (SW 14191 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 17341 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (BP 3 (DN (SW 833 0 1 0 0 [4,1,0,5,2])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 6) (SB (SW 5302 0 1 2 0 [6,0,1,7,2,3,4,5])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1764 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (DG 6 1))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14192 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 17342 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 7) (DF 7) (DF 6) (DF 8) (DF 6) (DF 7) (DF 7)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1764 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl249_ok : checkNarSlice certNarTbl 14626 sl249 = true := rfl

private def sl250 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (DG 6 1))) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 14188 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 17075 3 1 0 2 [7,6,8,2,3,0,1,5,4]))) (DG 7 1)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 7123 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 8) (DF 6) (DF 7) (DF 6) (DF 7)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1764 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DG 6 0) (DG 8 0)))) (BP 2 (DG 1 1) (BS 3 (DG 8 1) (BP 3 (DG 6 0) (DN (SW 14189 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 17331 3 1 0 2 [7,6,8,2,3,0,1,5,4])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 3 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1764 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl250_ok : checkNarSlice certNarTbl 14628 sl250 = true := rfl

private def sl251 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14250 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14211 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14210 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14195 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19114 2 1 0 3 [7,6,8,4,3,5,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 9516 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9600 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DG 1 1)) (BP 2 (DG 8 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1918 1 0 0 0 [7,7,4,3,6,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1775 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1765 0 2 0 0 [3,3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 1) (DF 6) (DF 0) (DF 0) (DF 0))
]
private theorem sl251_ok : checkNarSlice certNarTbl 14630 sl251 = true := rfl

private def sl252 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14251 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14212 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14212 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14196 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19143 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 1783 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1772 1 2 0 0 [7,7,4,3,8,5,6])) (DG 1 1)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1772 1 3 0 0 [5,5,3,4,6,7,8])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 3959 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (SB (SW 4047 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1565 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl252_ok : checkNarSlice certNarTbl 14631 sl252 = true := rfl

private def sl253 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14252 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14213 0 1 3 2 [0,2,1,6,7,8,3,4,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14213 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14197 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12622 2 1 0 3 [4,3,5,1,0,2,8,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 0) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (SB (SW 1765 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1777 0 2 0 0 [6,6,2,1,8,3,5])) (DG 1 1)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1765 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1777 0 3 0 0 [3,3,1,2,5,6,8])) (DG 2 1)) (DL 5)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 3))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 9523 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 1092 2 3 0 0 [1,3,5,2,6])) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl253_ok : checkNarSlice certNarTbl 14632 sl253 = true := rfl

private def sl254 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14254 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14222 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 19012 3 1 0 2 [7,6,8,2,3,0,1,5,4])) (DG 6 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 1918 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1775 1 0 0 0 [5,5,3,2,4,0,1])) (DG 6 0)) (DG 6 1)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 7525 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1765 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl254_ok : checkNarSlice certNarTbl 14633 sl254 = true := rfl

private def sl255 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14256 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14255 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14224 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14223 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 19116 3 1 0 2 [7,6,8,2,3,0,1,5,4])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (SB (SW 1918 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1775 1 0 0 0 [5,5,3,2,4,0,1])) (DG 6 0)) (BP 3 (DG 8 0) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 6) (SB (SW 7525 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 7525 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1765 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl255_ok : checkNarSlice certNarTbl 14634 sl255 = true := rfl

private def sl256 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (DG 6 1)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14225 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 19121 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 8) (DF 7) (DF 7) (DF 6) (DF 8) (DF 6) (DF 7) (DF 7)) (DF 1) (SB (SW 1918 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 472 3 2 0 0 [7,8,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (BP 3 (DG 8 0) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14227 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14226 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 19122 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (SB (SW 7141 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6)) (DF 1) (SB (SW 1918 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 473 3 2 0 0 [7,8,5])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl256_ok : checkNarSlice certNarTbl 14635 sl256 = true := rfl

private def sl257 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (DG 6 1)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 14219 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 17077 3 1 0 2 [7,6,8,2,3,0,1,5,4]))) (DG 7 1)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 7141 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 7141 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 7) (DF 6) (DF 7)) (DF 1) (SB (SW 1918 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1765 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (SB (SW 1172 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 8 0)) (BP 3 (DG 6 0) (DG 8 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 14221 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DG 6 0) (DN (SW 14220 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 17334 3 1 0 2 [7,6,8,2,3,0,1,5,4])))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 7141 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6)) (DF 1) (SB (SW 1918 1 0 0 0 [5,5,3,2,4,4,0,1])) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1765 0 2 0 0 [2,2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl257_ok : checkNarSlice certNarTbl 14637 sl257 = true := rfl

private def sl258 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14267 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19173 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17205 2 1 3 0 [5,6,4,2,3,1,8,7,0])) (DG 6 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 462 2 1 0 0 [4,5,2])) (DF 0) (DF 0) (DF 4) (SB (SW 2771 1 2 3 0 [0,1,2,3,4,6])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 714 2 3 0 0 [2,5,6,3])) (DF 0) (DF 0) (SB (SW 1054 2 3 0 0 [2,5,6,3,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl258_ok : checkNarSlice certNarTbl 14639 sl258 = true := rfl

private def sl259 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 14263 0 1 3 2 [0,1,3,2,7,8,4,5,6]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 17085 3 1 0 2 [8,7,3,1,2,0,6,5,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 3) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DR 3) (DN (SW 597 2 3 0 0 [2,5,6,3]))) (DL 3)) (DR 2)) (DL 2)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 3) (DN (SW 607 0 3 0 0 [1,0,3,7]))) (DL 3)) (DR 2)) (DL 2))) (DL 1)))) (DF 0) (DF 0) (DF 0)) (SB (SW 461 2 3 0 0 [4,6,7])) (DF 0) (DF 0) (DF 4) (SB (SW 4952 1 2 3 0 [0,1,2,3,4,6,8,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 3662 0 1 2 0 [7,0,8,3,2,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl259_ok : checkNarSlice certNarTbl 14640 sl259 = true := rfl

private def sl260 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 14262 0 1 3 2 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 17069 3 1 2 0 [7,8,6,3,2,1,5,4,0]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 462 2 1 0 0 [4,5,2])) (DF 0) (DF 0) (DF 4) (SB (SW 4953 1 2 3 0 [0,1,2,3,4,7,8,6])) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 607 1 2 0 0 [7,3,8,5])) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 992 2 3 0 0 [2,5,3,3,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl260_ok : checkNarSlice certNarTbl 14641 sl260 = true := rfl

private def sl261 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14266 0 1 3 2 [0,1,3,2,7,8,4,5,6])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19007 1 3 0 2 [3,1,2,8,7,0,5,6,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 1 2 0 0 [8,3,2,6])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 722 1 2 0 0 [8,3,2,6])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DL 8))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3703 0 2 3 0 [1,2,4,5,6,3,8])) (DR 3)) (DL 3)) (DR 2)) (DL 2)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 722 3 0 0 0 [3,8,7,0])) (DR 3)) (DL 3)) (DR 2)) (DL 2))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 0) (DF 0) (DF 0)) (SB (SW 462 2 1 0 0 [4,5,2])) (DF 0) (DF 0) (DF 4) (SB (SW 688 1 3 0 0 [0,1,3,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 392 3 1 0 0 [6,8,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl261_ok : checkNarSlice certNarTbl 14642 sl261 = true := rfl

private def sl262 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14265 0 1 3 2 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19005 1 3 2 0 [3,2,1,7,8,6,5,4,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3658 0 1 2 0 [6,0,7,3,2,4,5])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3128 1 0 2 0 [7,3,1,2,0,5])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DL 7))) (DL 6)))) (DF 3) (DF 3) (DF 3)) (SB (SW 462 2 1 0 0 [4,5,2])) (DF 0) (DF 0) (DF 4) (SB (SW 688 1 3 0 0 [0,1,3,6])) (DF 0) (DF 0) (DF 0)) (SB (SW 392 1 3 0 0 [5,3,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1367 2 3 0 0 [2,2,5,3,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl262_ok : checkNarSlice certNarTbl 14643 sl262 = true := rfl

private def sl263 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 14259 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 15809 2 3 1 0 [6,5,4,8,7,2,3,1,0]))) (DG 3 0))) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DR 3) (DN (SW 6757 0 2 3 0 [1,0,2,4,5,6,3,7,8]))) (DL 3))) (DL 2)) (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DR 3) (DN (SW 607 0 2 0 0 [1,0,2,4]))) (DL 3))) (DL 2))) (DL 1)))) (DF 0) (DF 0) (DF 0)) (SB (SW 484 2 3 0 0 [4,6,7])) (DF 0) (DF 0) (DF 4) (SB (SW 4957 1 2 3 0 [0,1,2,3,5,4,6,7])) (DF 0) (DF 0) (DF 0)) (SB (SW 3663 0 1 2 0 [7,0,8,3,2,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 6807 0 1 3 0 [4,0,5,1,2,3,6,7,8])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl263_ok : checkNarSlice certNarTbl 14644 sl263 = true := rfl

private def sl264 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 14260 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 17050 2 1 3 0 [5,6,4,2,3,1,8,7,0])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4879 0 1 2 0 [7,0,8,3,2,4,5,6]))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4272 1 2 0 0 [8,3,2,1,6,4,0]))) (DG 2 0)) (DG 0 1)) (DL 8))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (SB (SW 3661 0 1 3 0 [4,0,5,2,3,6,8])) (DF 2) (DF 2) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1074 1 3 0 0 [5,2,3,6,8])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DR 4)) (DL 4))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [5,7,3])) (DG 0 1)) (DG 0 0)) (DR 4)) (DL 4)))) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 329 1 2 0 0 [0,2,4])) (DF 0) (DF 0) (DF 4) (SB (SW 688 1 3 0 0 [0,1,3,7])) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 1002 2 3 0 0 [2,2,6,3,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl264_ok : checkNarSlice certNarTbl 14645 sl264 = true := rfl

private def sl265 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 14261 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 17083 2 1 0 3 [5,4,2,1,3,0,8,7,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 688 1 3 0 0 [5,2,3,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4733 0 1 3 0 [4,0,5,1,2,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (DR 4)) (DL 4)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DN (SW 4267 3 0 2 0 [3,7,6,8,0,4,5])) (DR 3)) (DL 3))) (DL 2)) (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DN (SW 722 3 0 0 0 [3,7,6,0])) (DR 3)) (DL 3))) (DL 2))) (DL 1))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 3 (BP 3 (DN (SW 82 0 0 0 0 [3,1,0])) (DR 2)) (DL 2)) (DR 3)) (DL 1)))) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)) (SB (SW 329 1 2 0 0 [0,2,4])) (DF 0) (DF 0) (DF 4) (SB (SW 688 1 3 0 0 [0,1,3,6])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1002 2 1 0 0 [8,8,5,7,3])) (DF 3) (DF 3) (DF 3))
]
private theorem sl265_ok : checkNarSlice certNarTbl 14646 sl265 = true := rfl

private def sl266 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14264 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18983 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6803 0 1 2 0 [7,0,8,1,3,2,4,5,6])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3124 1 2 0 0 [8,3,2,1,6,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DL 8))) (DL 7)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 6802 0 1 3 0 [4,0,5,1,2,3,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3123 1 3 0 0 [5,2,3,1,6,0])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DL 5))) (DL 4))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6758 0 2 3 0 [1,0,2,4,5,6,3,7,8])) (DR 3)) (DL 3)) (DR 2)) (DL 2)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 722 2 0 0 0 [2,5,4,0])) (DR 3)) (DL 3)) (DR 2)) (DL 2))) (DL 1))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)) (SB (SW 6439 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DF 0) (DF 0) (SB (SW 392 1 2 0 0 [0,2,4])) (SB (SW 688 1 2 0 0 [0,1,2,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl266_ok : checkNarSlice certNarTbl 14647 sl266 = true := rfl

private def st_14648 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,3,2] [[0],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[]] [] [] 7 7)]
private def t16 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1992 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 3 0 [0,2,5])) (DG 2 1)) (BP 3 (DN (SW 2219 0 2 1 0 [1,0,3,4])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 2 3 0 [1,2,7])) (DG 2 1)) (BP 3 (DN (SW 2218 0 1 2 0 [0,1,4,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 1 3 0 [0,2,5,8])) (DG 2 1)) (BP 3 (DN (SW 14874 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1989 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 2 0 [3,4,6])) (DG 2 1)) (BP 3 (DN (SW 2081 1 0 2 0 [3,4,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 3 0 [3,5,8])) (DG 2 1)) (BP 3 (DN (SW 2227 1 2 0 0 [4,3,6,0])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 2 0 3 0 [6,7,8])) (DG 2 1)) (BP 3 (DN (SW 2227 2 3 0 0 [7,6,8,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 1 3 0 [0,2,3,5])) (DG 2 1)) (BP 3 (DN (SW 14867 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1))))))
private theorem t16_ok : checkNarTree certNarTbl st_14648 15 t16 = true := rfl
private def t15 : NarTree := FR 3 t16 (DF 2) (SB (SW 3226 0 1 2 0 [8,2,0,1,5,7])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 655 0 1 0 0 [8,2,0,5])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2)
private theorem t15_ok : checkNarTree certNarTbl st_14648 7 t15 = true := checkNarTree_freeze_fast_of rfl t16_ok rfl
private def t14 : NarTree := FR 2 t15 (DF 1) (SB (SW 3205 3 0 1 0 [7,8,6,1,0,4])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (BP 1 (BS 3 (DL 7) (BP 3 (DN (SW 389 3 0 0 0 [7,8,1])) (DG 2 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)
private theorem t14_ok : checkNarTree certNarTbl st_14648 3 t14 = true := checkNarTree_freeze_fast_of rfl t15_ok rfl
private def t13 : NarTree := FR 1 t14 (DF 0) (SB (SW 8442 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 389 2 0 0 0 [4,6,0])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 2 (DL 4) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t13_ok : checkNarTree certNarTbl st_14648 1 t13 = true := checkNarTree_freeze_fast_of rfl t14_ok rfl
private def t12 : NarTree := FR 0 t13 (SB (SW 1091 1 2 0 0 [0,3,4,1,6])) (SB (SW 918 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 418 1 2 0 0 [0,4,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 37 1 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 12 3 0 0 0 [1,5])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0))) (DF 0) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)
private theorem t12_ok : checkNarTree certNarTbl st_14648 0 t12 = true := checkNarTree_freeze_fast_of rfl t13_ok rfl
private theorem st_14648_ok : ∃ st tr, certNarTbl.get 14648 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14648) (tr := t12) rfl (checkNarRoot_of rfl t12_ok)

private def st_14649 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [2,3,2] [[0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7)]
private def t21 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1992 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 3 0 [0,2,5])) (DG 2 1)) (BP 3 (DN (SW 2218 0 2 1 0 [1,0,6,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 2 3 0 [1,2,7])) (DG 2 1)) (BP 3 (DN (SW 2602 0 1 2 0 [0,1,3,4,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2602 0 1 3 0 [0,2,3,5,8])) (DG 2 1)) (BP 3 (DN (SW 14871 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1989 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 1 2 0 [0,1,4])) (DG 2 1)) (BP 3 (DN (SW 2091 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 1 3 0 [0,2,5])) (DG 2 1)) (BP 3 (DN (SW 11500 2 3 1 0 [7,6,3,1,0])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 2 3 0 [1,2,7])) (DG 2 1)) (BP 3 (DN (SW 2216 0 1 2 0 [0,1,3,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 1 3 0 [0,2,3,5])) (DG 2 1)) (BP 3 (DN (SW 14865 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1))) (DG 0 1))))))
private theorem t21_ok : checkNarTree certNarTbl st_14649 15 t21 = true := rfl
private def t20 : NarTree := FR 3 t21 (DF 2) (SB (SW 5962 1 2 0 0 [8,5,4,3,7,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 8) (DG 0 0)) (BS 1 (DL 8) (BP 1 (BS 2 (BP 2 (DG 7 0) (DG 1 1)) (BP 2 (DN (SW 389 1 0 0 0 [8,3,2])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DL 8) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2)
private theorem t20_ok : checkNarTree certNarTbl st_14649 7 t20 = true := checkNarTree_freeze_fast_of rfl t21_ok rfl
private def t19 : NarTree := FR 1 t20 (DF 0) (SB (SW 3226 0 2 3 0 [3,0,1,2,6,8])) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (DL 5) (BP 3 (DN (SW 296 0 2 0 0 [3,1,4])) (DG 2 1))) (DG 1 1)))) (BP 0 (BS 2 (DL 4) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)
private theorem t19_ok : checkNarTree certNarTbl st_14649 5 t19 = true := checkNarTree_freeze_fast_of rfl t20_ok rfl
private def t18 : NarTree := FR 2 t19 (DF 1) (SB (SW 4397 3 1 0 0 [7,6,4,3,2,0,1])) (DF 1) (DF 1) (SB (SW 1862 1 3 0 0 [6,6,4,5,7,7,8])) (DF 1) (DF 1) (DF 1)
private theorem t18_ok : checkNarTree certNarTbl st_14649 1 t18 = true := checkNarTree_freeze_fast_of rfl t19_ok rfl
private def t17 : NarTree := FR 0 t18 (SB (SW 1090 1 2 0 0 [0,3,4,1,6])) (SB (SW 3754 1 2 3 0 [0,4,5,1,6,2,8])) (DF 0) (DF 0) (SB (SW 3754 1 2 3 0 [0,4,5,1,6,2,8])) (DF 0) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0)
private theorem t17_ok : checkNarTree certNarTbl st_14649 0 t17 = true := checkNarTree_freeze_fast_of rfl t18_ok rfl
private theorem st_14649_ok : ∃ st tr, certNarTbl.get 14649 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14649) (tr := t17) rfl (checkNarRoot_of rfl t17_ok)

private def sl267 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14433 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19002 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14268 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18998 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 5 0)) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (SB (SW 392 1 2 0 0 [0,4,6])) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (SB (SW 1483 1 2 0 0 [0,3,4,1,7,6])) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 9532 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1759 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1759 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl267_ok : checkNarSlice certNarTbl 14650 sl267 = true := rfl

private def st_14651 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [2,0,2] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [2,3,2] [[2,0],[]] [] [] 7 7)]
private def t24 : NarTree := (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14442 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14436 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19044 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14283 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14292 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DN (SW 14271 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14280 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19042 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DN (SW 12620 1 2 0 3 [4,3,5,7,6,0,1,2])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 3330 0 1 2 0 [2,0,1,5,4,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9592 1 2 0 0 [5,4,3,7,8,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 9532 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2)) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,4,3,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2))) (DF 0) (SB (SW 1483 1 2 0 0 [0,3,4,1,7,6])) (DF 0))
private theorem t24_ok : checkNarTree certNarTbl st_14651 6 t24 = true := rfl
private def t23 : NarTree := FR 2 t24 (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1759 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)
private theorem t23_ok : checkNarTree certNarTbl st_14651 2 t23 = true := checkNarTree_freeze_fast_of rfl t24_ok rfl
private def t22 : NarTree := FR 1 t23 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1759 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0)
private theorem t22_ok : checkNarTree certNarTbl st_14651 0 t22 = true := checkNarTree_freeze_fast_of rfl t23_ok rfl
private theorem st_14651_ok : ∃ st tr, certNarTbl.get 14651 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14651) (tr := t22) rfl (checkNarRoot_of rfl t22_ok)

private def st_14652 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [3,0,3] [[0],[0]] [] [] 1 7),(NF [3,1,3] [[],[2,0]] [] [] 1 7),(NF [3,2,3] [[],[2,0]] [] [] 1 7)]
private def t27 : NarTree := (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14440 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14284 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14293 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14284 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14293 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DN (SW 14272 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14281 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14281 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DN (SW 19073 1 2 0 3 [4,3,5,0,1,2,7,8,6])))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 1390 1 0 0 0 [7,5,3,6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1336 1 0 0 0 [7,7,5,3,6,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 1759 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2)) (DF 2) (SB (SW 1390 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1336 1 3 0 0 [0,0,3,5,2,7])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,5,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2))) (DF 0) (SB (SW 1759 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0))
private theorem t27_ok : checkNarTree certNarTbl st_14652 6 t27 = true := rfl
private def t26 : NarTree := FR 2 t27 (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9533 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)
private theorem t26_ok : checkNarTree certNarTbl st_14652 2 t26 = true := checkNarTree_freeze_fast_of rfl t27_ok rfl
private def t25 : NarTree := FR 1 t26 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1551 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)
private theorem t25_ok : checkNarTree certNarTbl st_14652 0 t25 = true := checkNarTree_freeze_fast_of rfl t26_ok rfl
private theorem st_14652_ok : ∃ st tr, certNarTbl.get 14652 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14652) (tr := t25) rfl (checkNarRoot_of rfl t25_ok)

private def sl268 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14441 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14295 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14304 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14285 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14294 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DN (SW 14273 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14282 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14303 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 19076 1 2 3 0 [3,4,5,6,7,8,0,1,2])))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (DF 2) (SB (SW 688 1 2 0 0 [7,4,3,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1074 1 2 0 0 [7,4,3,8,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 1483 1 2 0 0 [7,4,3,8,5,6])) (DF 2)) (DF 2) (SB (SW 7161 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (SB (SW 7161 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (SB (SW 7547 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1759 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1759 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl268_ok : checkNarSlice certNarTbl 14653 sl268 = true := rfl

private def st_14654 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0,0],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[0]] [] [] 7 7),(NF [3,1,3] [[0],[0,0]] [] [] 7 7),(NF [3,2,3] [[0],[0,0]] [] [] 7 7)]
private def t30 : NarTree := (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 1992 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2012 0 2 3 0 [1,2,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2013 0 1 3 0 [0,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 5 0) (BP 3 (DN (SW 1989 0 1 2 0 [0,1,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2082 1 0 3 0 [3,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2082 1 0 3 0 [3,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2025 3 1 0 0 [7,6,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2025 3 1 0 0 [7,6,3])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (DG 0 0)) (BS 1 (DL 7) (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 389 1 0 0 0 [7,3,2])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (DL 7) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 6) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 499 1 3 0 0 [3,5,6])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (SB (SW 12 1 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 380 1 2 0 0 [0,4,1])) (DF 0))
private theorem t30_ok : checkNarTree certNarTbl st_14654 6 t30 = true := rfl
private def t29 : NarTree := FR 2 t30 (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1)
private theorem t29_ok : checkNarTree certNarTbl st_14654 2 t29 = true := checkNarTree_freeze_fast_of rfl t30_ok rfl
private def t28 : NarTree := FR 1 t29 (DF 0) (DF 5) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)
private theorem t28_ok : checkNarTree certNarTbl st_14654 0 t28 = true := checkNarTree_freeze_fast_of rfl t29_ok rfl
private theorem st_14654_ok : ∃ st tr, certNarTbl.get 14654 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14654) (tr := t28) rfl (checkNarRoot_of rfl t28_ok)

private def sl269 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14439 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14435 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19061 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14289 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14277 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19051 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 9532 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9601 1 2 0 0 [5,4,3,7,8,6,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 2) (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,4,3,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 1483 1 2 0 0 [0,3,4,1,7,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1759 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1759 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl269_ok : checkNarSlice certNarTbl 14655 sl269 = true := rfl

private def sl270 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14437 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14446 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19063 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14290 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14278 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19053 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 4 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 1 1)) (DG 4 0)) (DG 0 1)))))) (DF 2) (SB (SW 1759 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1771 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 6) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 3277 3 2 1 0 [2,6,8,0,5,3])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,5,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 1783 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 9534 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1553 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl270_ok : checkNarSlice certNarTbl 14656 sl270 = true := rfl

private def sl271 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 1992 0 1 2 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2011 0 2 3 0 [1,2,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2011 0 1 3 0 [0,2,4])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2011 0 1 3 0 [0,2,4])) (DG 2 1))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (BP 3 (DN (SW 1989 0 1 2 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2091 0 1 2 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2092 0 1 3 0 [0,2,4])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2092 0 2 3 0 [1,2,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2007 0 1 3 0 [0,2,4])) (DG 2 1))) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 5453 1 2 3 0 [0,3,4,1,6,2,7,8])) (DF 0) (DF 0) (SB (SW 5453 1 2 3 0 [0,3,4,1,6,2,7,8])) (DF 0) (SB (SW 380 1 2 0 0 [0,3,1])) (DF 0)) (DF 2) (SB (SW 1862 1 2 0 0 [7,7,4,3,8,8,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 6) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl271_ok : checkNarSlice certNarTbl 14657 sl271 = true := rfl

private def sl272 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14438 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14447 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19069 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14291 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14279 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19068 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (DF 2) (SB (SW 1483 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1571 1 2 0 0 [7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 2) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (SB (SW 7548 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1783 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl272_ok : checkNarSlice certNarTbl 14658 sl272 = true := rfl

private def st_14659 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [0,3,0] [[1],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0,1],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[1]] [] [] 7 7),(NF [3,1,3] [[0],[0,1]] [] [] 7 7),(NF [3,2,3] [[0],[0,1]] [] [] 7 7)]
private def t32 : NarTree := (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 3 1 0 [2,0,7,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3367 1 3 0 0 [5,3,7,6,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3367 1 3 0 0 [5,3,7,6,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2091 0 1 2 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2227 1 3 0 0 [5,3,6,0])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2216 0 1 2 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 3366 1 3 0 0 [5,3,7,6,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DG 0 1)))))) (DF 1) (SB (SW 6244 1 3 0 0 [4,5,3,7,8,6,0,2])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (BP 1 (BS 3 (BP 3 (DN (SW 3367 1 3 0 0 [5,3,7,6,0,2])) (DG 2 1)) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 779 3 0 0 0 [5,7,6,2])) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 1 0)) (BS 2 (DL 4) (BP 2 (BS 3 (BP 3 (DN (SW 389 3 0 0 0 [5,6,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 2 (DL 4) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
private theorem t32_ok : checkNarTree certNarTbl st_14659 1 t32 = true := rfl
private def t31 : NarTree := FR 0 t32 (SB (SW 1193 1 3 0 0 [0,0,3,5,2,7])) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)
private theorem t31_ok : checkNarTree certNarTbl st_14659 0 t31 = true := checkNarTree_freeze_fast_of rfl t32_ok rfl
private theorem st_14659_ok : ∃ st tr, certNarTbl.get 14659 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14659) (tr := t31) rfl (checkNarRoot_of rfl t31_ok)

private def st_14660 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[0],[0]] [] [] 7 7),(NF [1,3,1] [[0],[0]] [] [] 7 7),(NF [2,1,2] [[0],[0]] [] [] 7 7),(NF [3,0,3] [[2,0],[]] [] [] 7 7),(NF [3,1,3] [[0],[0]] [] [] 7 7),(NF [3,2,3] [[0],[0]] [] [] 7 7)]
private def t37 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1992 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 4 1)) (BP 3 (DN (SW 2093 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2218 0 2 1 0 [1,0,5,2])) (DG 4 1)) (BP 3 (DN (SW 2218 0 2 1 0 [1,0,5,2])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11465 3 1 0 2 [7,6,8,2])) (DG 6 0)) (BP 3 (DN (SW 2602 0 1 2 0 [0,1,2,3,5])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2220 0 1 3 0 [0,4,6,7])) (DG 6 0)) (BP 3 (DN (SW 14869 1 3 2 0 [4,3,2,7,8,6,5,0,1])) (DG 6 0))) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1989 0 1 2 0 [0,1,3])) (DG 4 1)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 3 0 [2,4,6])) (DG 4 1)) (BP 3 (DN (SW 2091 0 1 2 0 [0,1,3])) (DG 4 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2081 1 0 3 0 [2,4,6])) (DG 4 1)) (BP 3 (DN (SW 2227 1 3 0 0 [4,2,6,0])) (DG 4 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11464 3 1 0 2 [7,6,8,2])) (DG 6 0)) (BP 3 (DN (SW 2216 0 1 2 0 [0,1,2,3])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11492 1 2 0 3 [3,2,4,7,6])) (DG 6 0)) (BP 3 (DN (SW 12204 3 1 0 2 [7,6,4,2,3,0,1,5])) (DG 6 0))) (DG 1 1))) (DG 0 1))))))
private theorem t37_ok : checkNarTree certNarTbl st_14660 15 t37 = true := rfl
private def t36 : NarTree := FR 2 t37 (DF 1) (SB (SW 5961 1 3 0 0 [5,3,4,2,8,6,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (DG 0 0)) (BS 1 (DL 5) (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (BP 3 (DN (SW 389 1 0 0 0 [5,2,1])) (DG 6 0))) (DG 0 1)))) (BP 0 (BS 1 (DL 5) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1)
private theorem t36_ok : checkNarTree certNarTbl st_14660 11 t36 = true := checkNarTree_freeze_fast_of rfl t37_ok rfl
private def t35 : NarTree := FR 0 t36 (SB (SW 1090 1 2 0 0 [0,2,3,1,5])) (SB (SW 2780 1 2 3 0 [0,3,4,1,5,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 418 1 3 0 0 [0,4,6])) (DG 4 1)) (BP 3 (DG 6 0) (DG 4 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 12 1 0 0 0 [0,4])) (DF 1) (DF 1) (DF 1))) (DF 0) (SB (SW 380 1 2 0 0 [0,3,1])) (DF 0)
private theorem t35_ok : checkNarTree certNarTbl st_14660 10 t35 = true := checkNarTree_freeze_fast_of rfl t36_ok rfl
private def t34 : NarTree := FR 1 t35 (DF 0) (SB (SW 3205 3 0 2 0 [4,6,2,0,1,5])) (DF 0) (DF 0) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 1 0)) (BS 2 (DL 3) (BP 2 (BS 3 (DL 4) (BP 3 (DN (SW 389 3 0 0 0 [4,6,0])) (DR 4))) (DG 1 1)))) (BP 0 (BS 2 (DL 3) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 12 2 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)
private theorem t34_ok : checkNarTree certNarTbl st_14660 8 t34 = true := checkNarTree_freeze_fast_of rfl t35_ok rfl
private def t33 : NarTree := FR 3 t34 (DF 4) (SB (SW 4100 0 2 1 0 [6,1,0,8,7,2,4])) (DF 4) (DF 4) (SB (SW 1862 1 2 0 0 [7,7,4,3,8,8,5])) (DF 4) (DF 6) (DF 4)
private theorem t33_ok : checkNarTree certNarTbl st_14660 0 t33 = true := checkNarTree_freeze_fast_of rfl t34_ok rfl
private theorem st_14660_ok : ∃ st tr, certNarTbl.get 14660 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14660) (tr := t33) rfl (checkNarRoot_of rfl t33_ok)

private def sl273 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14443 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19003 3 1 2 0 [7,8,6,3,2,5,4,0,1])) (DG 6 0)) (DG 7 1)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14299 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18999 3 1 2 0 [7,8,6,3,2,5,4,0,1])) (DG 6 0)) (DG 7 1)) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (SB (SW 392 1 2 0 0 [0,3,4])) (SB (SW 688 1 2 0 0 [0,2,3,4])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 6 0)) (DG 7 1)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (SB (SW 1483 1 2 0 0 [0,2,3,1,5,4])) (DF 0)) (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 7547 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1759 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1759 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl273_ok : checkNarSlice certNarTbl 14661 sl273 = true := rfl

private def sl274 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14445 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14444 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 19084 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14301 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14300 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 19074 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0))) (DG 1 1)) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 3 0)) (DG 0 1)))))) (DF 6) (DF 6) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 6 0))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (SB (SW 1483 1 2 0 0 [0,2,3,1,5,4])) (DF 0)) (DF 6) (SB (SW 7547 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (SB (SW 7547 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 1759 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 1759 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl274_ok : checkNarSlice certNarTbl 14662 sl274 = true := rfl

private def sl275 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DG 2 1)) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 4 1)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 14287 0 2 1 3 [1,0,2,3,4,5,6,8,7]))) (BP 3 (DG 2 1) (DN (SW 14275 0 2 1 3 [1,0,2,3,4,5,6,8,7])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17256 3 2 1 0 [8,7,6,5,4,3,2,1,0])))) (DG 1 1)) (DG 4 1)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 1 1)) (DG 4 1)) (DG 0 1)))))) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1336 2 0 0 0 [8,8,5,3,6,1])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 6249 0 2 3 0 [0,1,2,4,5,6,8,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1552 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 1782 2 3 0 0 [1,1,3,5,2,8,6])) (DF 0))
]
private theorem sl275_ok : checkNarSlice certNarTbl 14663 sl275 = true := rfl

private def st_14664 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[0]] [] [] 1 7)]
private def d43 : NarDesubTree := (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14474 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14464 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14412 2 1 0 3 [7,6,8,4,3,5,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 14341 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14351 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14412 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 1)) (BP 3 (DN (SW 14341 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 8 1))) (BS 3 (DG 8 0) (BP 3 (DN (SW 14351 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 8 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14340 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14350 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DN (SW 14329 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DN (SW 14337 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 8 0) (BP 3 (DN (SW 14338 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DN (SW 14404 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14338 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DN (SW 14404 2 1 0 3 [7,6,8,4,3,5,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19254 1 3 0 2 [5,3,4,0,2,1,7,8,6])) (DN (SW 19414 1 0 2 3 [3,4,5,0,1,2,7,6,8])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DN (SW 2601 0 1 2 0 [0,1,3,4,7])))))) (DG 0 1)))))
private theorem d43_ok : checkNarDesubTree certNarTbl st_14664 15 A0 d43 = true := rfl
private def t42 : NarTree := D d43
private theorem t42_ok : checkNarTree certNarTbl st_14664 15 t42 = true := checkNarTree_desub_of d43_ok
private def t41 : NarTree := FR 3 t42 (DF 2) (SB (SW 4612 0 1 2 0 [2,0,1,3,5,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 9594 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DG 8 0))) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 9533 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2)
private theorem t41_ok : checkNarTree certNarTbl st_14664 7 t41 = true := checkNarTree_freeze_fast_of rfl t42_ok rfl
private def t40 : NarTree := FR 2 t41 (DF 1) (SB (SW 1390 1 0 0 0 [7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 8) (BP 3 (DN (SW 1336 1 0 0 0 [7,7,4,3,6,0])) (DR 8))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [6,2])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2))) (DF 1) (SB (SW 1759 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1)
private theorem t40_ok : checkNarTree certNarTbl st_14664 3 t40 = true := checkNarTree_freeze_fast_of rfl t41_ok rfl
private def t39 : NarTree := FR 0 t40 (DF 1) (SB (SW 1390 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1336 1 2 0 0 [0,0,3,4,1,7])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 2 0 0 0 [1,7])) (DR 1))) (DR 0)) (DL 0)))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 1 (BP 1 (BS 3 (DL 1) (BP 3 (DN (SW 91 1 0 0 0 [0,5,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1))) (DF 1))) (DF 0) (SB (SW 1759 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)
private theorem t39_ok : checkNarTree certNarTbl st_14664 2 t39 = true := checkNarTree_freeze_fast_of rfl t40_ok rfl
private def t38 : NarTree := FR 1 t39 (DF 0) (SB (SW 756 0 2 0 0 [3,0,1,4])) (DF 0) (DF 0) (SB (SW 1551 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)
private theorem t38_ok : checkNarTree certNarTbl st_14664 0 t38 = true := checkNarTree_freeze_fast_of rfl t39_ok rfl
private theorem st_14664_ok : ∃ st tr, certNarTbl.get 14664 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14664) (tr := t38) rfl (checkNarRoot_of rfl t38_ok)

private def st_14665 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[0]] [] [] 1 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[0]] [] [] 1 7),(NF [3,1,3] [[],[2,0]] [] [] 1 7),(NF [3,2,3] [[0],[0]] [] [] 1 7)]
private def d49 : NarDesubTree := (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14473 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14420 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14420 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 14353 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14362 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14413 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (BP 3 (DN (SW 14342 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 6 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14352 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 6 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14342 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14352 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (BP 3 (DN (SW 14331 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 14339 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14339 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DN (SW 14405 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14361 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DN (SW 14411 2 1 3 0 [5,6,3,4,8,7,1,0,2])))) (BS 3 (DG 2 0) (BP 3 (DN (SW 14411 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 19418 1 2 3 0 [3,4,5,6,7,8,0,1,2])))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DN (SW 2601 2 1 3 0 [5,6,3,4,7])))))) (DG 0 1)))))
private theorem d49_ok : checkNarDesubTree certNarTbl st_14665 15 A0 d49 = true := rfl
private def t48 : NarTree := D d49
private theorem t48_ok : checkNarTree certNarTbl st_14665 15 t48 = true := checkNarTree_desub_of d49_ok
private def t47 : NarTree := FR 3 t48 (DF 2) (SB (SW 1390 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DL 8) (BP 2 (DN (SW 1336 1 2 0 0 [7,7,4,3,8,5])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 2 0))))) (DF 2) (SB (SW 1759 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2)
private theorem t47_ok : checkNarTree certNarTbl st_14665 7 t47 = true := checkNarTree_freeze_fast_of rfl t48_ok rfl
private def t46 : NarTree := FR 2 t47 (DF 1) (SB (SW 1390 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1336 1 3 0 0 [5,5,3,4,6,7])) (DR 6))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [5,6,4])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2))) (DF 1) (SB (SW 1759 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1)
private theorem t46_ok : checkNarTree certNarTbl st_14665 3 t46 = true := checkNarTree_freeze_fast_of rfl t47_ok rfl
private def t45 : NarTree := FR 0 t46 (DF 1) (SB (SW 7125 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (SB (SW 7125 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (SB (SW 7549 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0)
private theorem t45_ok : checkNarTree certNarTbl st_14665 2 t45 = true := checkNarTree_freeze_fast_of rfl t46_ok rfl
private def t44 : NarTree := FR 1 t45 (DF 0) (SB (SW 756 2 3 0 0 [3,5,6,4])) (DF 0) (DF 0) (SB (SW 1551 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0)
private theorem t44_ok : checkNarTree certNarTbl st_14665 0 t44 = true := checkNarTree_freeze_fast_of rfl t45_ok rfl
private theorem st_14665_ok : ∃ st tr, certNarTbl.get 14665 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14665) (tr := t44) rfl (checkNarRoot_of rfl t44_ok)

private def st_14666 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7)]
private def t53 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14472 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14457 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14414 2 1 0 3 [7,6,8,4,3,5,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 14383 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14392 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14414 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14383 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (BS 3 (DG 8 0) (BP 3 (DN (SW 14392 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14347 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14335 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 8 0) (BP 3 (DN (SW 14380 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14380 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19280 1 3 0 2 [5,3,4,0,2,1,7,8,6])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 9533 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9603 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DG 1 1)) (BP 2 (DG 8 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2))
private theorem t53_ok : checkNarTree certNarTbl st_14666 7 t53 = true := rfl
private def t52 : NarTree := FR 2 t53 (DF 1) (SB (SW 1390 1 0 0 0 [7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (BS 3 (DL 8) (BP 3 (DN (SW 1336 1 0 0 0 [7,7,4,3,6,0])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 49 0 0 0 0 [6,2])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 1759 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1)
private theorem t52_ok : checkNarTree certNarTbl st_14666 3 t52 = true := checkNarTree_freeze_fast_of rfl t53_ok rfl
private def t51 : NarTree := FR 0 t52 (DF 1) (SB (SW 1390 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1336 1 2 0 0 [0,0,3,4,1,7])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 2 0 0 0 [1,7])) (DR 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 1 (BP 1 (BS 3 (DL 1) (BP 3 (DN (SW 91 1 0 0 0 [0,5,3])) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 1))) (DF 0) (SB (SW 1759 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)
private theorem t51_ok : checkNarTree certNarTbl st_14666 2 t51 = true := checkNarTree_freeze_fast_of rfl t52_ok rfl
private def t50 : NarTree := FR 1 t51 (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1551 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)
private theorem t50_ok : checkNarTree certNarTbl st_14666 0 t50 = true := checkNarTree_freeze_fast_of rfl t51_ok rfl
private theorem st_14666_ok : ∃ st tr, certNarTbl.get 14666 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14666) (tr := t50) rfl (checkNarRoot_of rfl t50_ok)

private def st_14667 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t57 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14468 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14458 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14463 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14453 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19126 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14415 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14382 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (BS 3 (DG 8 1) (BP 3 (DN (SW 14391 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14348 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14330 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 8 1) (BP 3 (DN (SW 14379 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19124 3 1 2 0 [7,8,6,5,4,3,2,0,1])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19146 3 1 0 2 [7,6,8,5,3,4,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (BS 3 (DG 2 0) (BP 3 (DG 5 1) (DG 2 1))))) (DG 0 1)))))) (DF 1) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 2 1)) (BP 3 (DN (SW 6268 1 0 3 0 [4,3,5,1,2,7,6,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 9534 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1))
private theorem t57_ok : checkNarTree certNarTbl st_14667 11 t57 = true := rfl
private def t56 : NarTree := FR 3 t57 (DF 2) (SB (SW 1759 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1771 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6))) (DF 1) (DF 8) (DF 1) (DF 1) (DF 8) (DF 1) (DF 8) (DF 1))) (DF 2) (DF 2) (DF 2)
private theorem t56_ok : checkNarTree certNarTbl st_14667 3 t56 = true := checkNarTree_freeze_fast_of rfl t57_ok rfl
private def t55 : NarTree := FR 0 t56 (DF 1) (DF 6) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 740 2 3 0 0 [1,2,8,6])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 91 1 0 0 0 [0,5,4])) (DR 1))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 53 3 0 0 0 [1,7])) (DF 1))) (DF 0) (SB (SW 1783 1 3 0 0 [0,0,3,5,2,7,6])) (DF 0)
private theorem t55_ok : checkNarTree certNarTbl st_14667 2 t55 = true := checkNarTree_freeze_fast_of rfl t56_ok rfl
private def t54 : NarTree := FR 1 t55 (DF 0) (DF 5) (DF 0) (DF 0) (SB (SW 1553 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0)
private theorem t54_ok : checkNarTree certNarTbl st_14667 0 t54 = true := checkNarTree_freeze_fast_of rfl t55_ok rfl
private theorem st_14667_ok : ∃ st tr, certNarTbl.get 14667 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14667) (tr := t54) rfl (checkNarRoot_of rfl t54_ok)

private def st_14668 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [2,3,2] [[0],[2,0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t61 : NarTree := (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14467 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1)) (BP 3 (DN (SW 14459 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14427 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1)) (BP 3 (DN (SW 14394 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14403 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14416 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14384 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14393 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1)))) (BP 2 (BS 3 (BP 3 (DN (SW 14349 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14336 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 6 0) (BP 3 (DN (SW 14381 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14402 2 1 3 0 [5,6,3,4,8,7,1,0,2])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 19150 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DG 2 1))))) (DG 0 1)))))) (DF 2) (SB (SW 1759 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1771 1 2 0 0 [7,7,4,3,8,5,6])) (DG 1 1)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2))
private theorem t61_ok : checkNarTree certNarTbl st_14668 7 t61 = true := rfl
private def t60 : NarTree := FR 2 t61 (DF 1) (DF 8) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 3 (DL 6) (BP 3 (DN (SW 1337 1 3 0 0 [5,5,3,4,6,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DN (SW 91 1 0 0 0 [5,6,4])) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1)
private theorem t60_ok : checkNarTree certNarTbl st_14668 3 t60 = true := checkNarTree_freeze_fast_of rfl t61_ok rfl
private def t59 : NarTree := FR 0 t60 (DF 1) (SB (SW 4793 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0) (DF 0) (SB (SW 4793 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0) (SB (SW 4793 2 1 3 0 [1,5,6,0,3,4,8,7])) (DF 0)
private theorem t59_ok : checkNarTree certNarTbl st_14668 2 t59 = true := checkNarTree_freeze_fast_of rfl t60_ok rfl
private def t58 : NarTree := FR 1 t59 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1553 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0)
private theorem t58_ok : checkNarTree certNarTbl st_14668 0 t58 = true := checkNarTree_freeze_fast_of rfl t59_ok rfl
private theorem st_14668_ok : ∃ st tr, certNarTbl.get 14668 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14668) (tr := t58) rfl (checkNarRoot_of rfl t58_ok)

private def st_14669 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[]] [] [] 7 7),(NF [3,1,3] [[2],[2]] [] [] 7 7),(NF [3,2,3] [[2,0],[]] [] [] 7 7)]
private def t65 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14475 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14417 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 14431 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1)) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14417 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (BS 3 (BP 3 (DN (SW 14431 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))) (BP 2 (BS 3 (BP 3 (DN (SW 14357 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (BS 3 (BP 3 (DN (SW 14408 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 14408 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (DG 7 1)) (BS 3 (BP 3 (DN (SW 19071 3 1 0 2 [7,6,8,2,3,0,1,5,4])) (DG 6 0)) (DG 7 1)))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 7 0) (DG 6 0)) (DG 7 1)))) (DG 0 1)))))) (DF 1) (SB (SW 1390 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1336 1 0 0 0 [5,5,3,2,4,0])) (DG 6 0)) (DG 6 1)) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 1759 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1))
private theorem t65_ok : checkNarTree certNarTbl st_14669 11 t65 = true := rfl
private def t64 : NarTree := FR 0 t65 (DF 1) (SB (SW 1390 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 1336 1 2 0 0 [0,0,2,3,1,5])) (DG 6 0)) (DG 7 1)) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,3,2])) (DG 4 0)) (DG 5 1)) (DR 0)) (DL 0)))) (DF 1))) (DF 0) (SB (SW 1759 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)
private theorem t64_ok : checkNarTree certNarTbl st_14669 10 t64 = true := checkNarTree_freeze_fast_of rfl t65_ok rfl
private def t63 : NarTree := FR 3 t64 (DF 6) (DF 7) (DF 6) (DF 6) (SB (SW 7549 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)
private theorem t63_ok : checkNarTree certNarTbl st_14669 2 t63 = true := checkNarTree_freeze_fast_of rfl t64_ok rfl
private def t62 : NarTree := FR 1 t63 (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1551 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)
private theorem t62_ok : checkNarTree certNarTbl st_14669 0 t62 = true := checkNarTree_freeze_fast_of rfl t63_ok rfl
private theorem st_14669_ok : ∃ st tr, certNarTbl.get 14669 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14669) (tr := t62) rfl (checkNarRoot_of rfl t62_ok)

private def st_14670 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[]] [] [] 7 7),(NF [2,0,2] [[0],[0]] [] [] 1 7),(NF [2,1,2] [[],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[0]] [] [] 1 7),(NF [3,1,3] [[2],[2,0]] [] [] 1 7),(NF [3,2,3] [[2,0],[0]] [] [] 1 7)]
private def t69 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14476 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14477 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14419 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0)) (BP 3 (DN (SW 14418 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 14432 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14419 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14418 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (BS 3 (DG 8 1) (BP 3 (DN (SW 14432 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))) (BP 2 (BS 3 (BP 3 (DN (SW 14359 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 14358 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (BS 3 (DG 8 1) (BP 3 (DN (SW 14409 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 14409 2 1 0 3 [5,4,3,2,1,0,8,7,6])) (DG 6 0))) (BS 3 (DG 6 1) (BP 3 (DN (SW 19148 3 1 0 2 [7,6,8,2,3,0,1,5,4])) (DG 6 0))))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (DG 6 1) (BP 3 (DG 7 0) (DG 6 0))))) (DG 0 1)))))) (DF 1) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 8 0) (DG 6 0)) (BP 3 (DN (SW 1336 1 0 0 0 [5,5,3,2,4,0])) (DG 6 0))) (DG 0 1)) (DG 0 0)) (DG 1 0))))) (DF 1) (SB (SW 1759 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1))
private theorem t69_ok : checkNarTree certNarTbl st_14670 11 t69 = true := rfl
private def t68 : NarTree := FR 0 t69 (DF 1) (DF 6) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DN (SW 1336 1 2 0 0 [0,0,2,3,1,5])) (DG 6 0))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 0) (DG 4 0)) (BP 3 (DG 6 0) (DG 4 0))) (DR 0)) (DL 0)))) (DF 1))) (DF 0) (SB (SW 1759 1 2 0 0 [0,0,2,3,1,5,4])) (DF 0)
private theorem t68_ok : checkNarTree certNarTbl st_14670 10 t68 = true := checkNarTree_freeze_fast_of rfl t69_ok rfl
private def t67 : NarTree := FR 3 t68 (DF 6) (SB (SW 7549 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (SB (SW 7549 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)
private theorem t67_ok : checkNarTree certNarTbl st_14670 2 t67 = true := checkNarTree_freeze_fast_of rfl t68_ok rfl
private def t66 : NarTree := FR 1 t67 (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 1551 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0)
private theorem t66_ok : checkNarTree certNarTbl st_14670 0 t66 = true := checkNarTree_freeze_fast_of rfl t67_ok rfl
private theorem st_14670_ok : ∃ st tr, certNarTbl.get 14670 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14670) (tr := t66) rfl (checkNarRoot_of rfl t66_ok)

private def st_14671 : NState := [(NF [0,1,0] [[],[2,0]] [] [] 1 7),(NF [0,2,0] [[0],[2,0]] [] [] 1 7),(NF [0,3,0] [[0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[]] [] [] 7 7),(NF [1,2,1] [[2,0],[2]] [] [] 7 7),(NF [1,3,1] [[2,0],[2]] [] [] 7 7),(NF [2,0,2] [[2,0],[0]] [] [] 1 7),(NF [2,1,2] [[2],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7)]
private def t72 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14466 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14454 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14455 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14451 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19140 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 14425 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14389 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 14388 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 14377 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 19132 2 1 3 0 [7,8,6,4,5,3,1,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 4 1) (DG 1 1))) (DG 0 1)))))) (DF 2) (SB (SW 9534 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9604 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DG 1 1)) (BP 2 (DG 8 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1759 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1771 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t72_ok : checkNarTree certNarTbl st_14671 3 t72 = true := rfl
private def t71 : NarTree := FR 0 t72 (DF 1) (DF 6) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,6,8,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (DL 1) (BP 3 (DN (SW 91 1 0 0 0 [0,5,3])) (DR 1))) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 53 2 0 0 0 [1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (SB (SW 1783 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0)
private theorem t71_ok : checkNarTree certNarTbl st_14671 2 t71 = true := checkNarTree_freeze_fast_of rfl t72_ok rfl
private def t70 : NarTree := FR 1 t71 (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 1553 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0)
private theorem t70_ok : checkNarTree certNarTbl st_14671 0 t70 = true := checkNarTree_freeze_fast_of rfl t71_ok rfl
private theorem st_14671_ok : ∃ st tr, certNarTbl.get 14671 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_14671) (tr := t70) rfl (checkNarRoot_of rfl t70_ok)

theorem nar_part31_ok : ∀ i, 14249 ≤ i → i < 14672 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 14486
  · 
    by_cases h1 : i < 14354
    · 
      by_cases h2 : i < 14305
      · 
        by_cases h3 : i < 14272
        · 
          by_cases h4 : i < 14262
          · 
            by_cases h5 : i < 14254
            · 
              by_cases h6 : i < 14252
              · 
                by_cases h7 : i < 14251
                · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 14251; omega)
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 14252; omega)
              · 
                by_cases h8 : i < 14253
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 14253; omega)
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 14254; omega)
            · 
              by_cases h9 : i < 14258
              · 
                by_cases h10 : i < 14256
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 14256; omega)
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 14258; omega)
              · 
                by_cases h11 : i < 14260
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 14260; omega)
                · 
                  by_cases h12 : i < 14261
                  · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 14261; omega)
                  · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 14262; omega)
          · 
            by_cases h13 : i < 14266
            · 
              by_cases h14 : i < 14264
              · 
                by_cases h15 : i < 14263
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 14263; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 14264; omega)
              · 
                by_cases h16 : i < 14265
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 14265; omega)
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 14266; omega)
            · 
              by_cases h17 : i < 14268
              · 
                by_cases h18 : i < 14267
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 14267; omega)
                · exact (by omega : 14267 = i) ▸ st_14267_ok
              · 
                by_cases h19 : i < 14270
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 14270; omega)
                · 
                  by_cases h20 : i < 14271
                  · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 14271; omega)
                  · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 14272; omega)
        · 
          by_cases h21 : i < 14285
          · 
            by_cases h22 : i < 14276
            · 
              by_cases h23 : i < 14274
              · 
                by_cases h24 : i < 14273
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 14273; omega)
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 14274; omega)
              · 
                by_cases h25 : i < 14275
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 14275; omega)
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 14276; omega)
            · 
              by_cases h26 : i < 14279
              · 
                by_cases h27 : i < 14277
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 14277; omega)
                · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 14279; omega)
              · 
                by_cases h28 : i < 14281
                · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 14281; omega)
                · 
                  by_cases h29 : i < 14283
                  · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 14283; omega)
                  · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 14285; omega)
          · 
            by_cases h30 : i < 14295
            · 
              by_cases h31 : i < 14289
              · 
                by_cases h32 : i < 14287
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 14287; omega)
                · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 14289; omega)
              · 
                by_cases h33 : i < 14291
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 14291; omega)
                · 
                  by_cases h34 : i < 14293
                  · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 14293; omega)
                  · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 14295; omega)
            · 
              by_cases h35 : i < 14299
              · 
                by_cases h36 : i < 14297
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 14297; omega)
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 14299; omega)
              · 
                by_cases h37 : i < 14301
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 14301; omega)
                · 
                  by_cases h38 : i < 14303
                  · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 14303; omega)
                  · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 14305; omega)
      · 
        by_cases h39 : i < 14329
        · 
          by_cases h40 : i < 14315
          · 
            by_cases h41 : i < 14310
            · 
              by_cases h42 : i < 14307
              · 
                by_cases h43 : i < 14306
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 14306; omega)
                · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 14307; omega)
              · 
                by_cases h44 : i < 14309
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 14309; omega)
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 14310; omega)
            · 
              by_cases h45 : i < 14312
              · 
                by_cases h46 : i < 14311
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 14311; omega)
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 14312; omega)
              · 
                by_cases h47 : i < 14313
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 14313; omega)
                · 
                  by_cases h48 : i < 14314
                  · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 14314; omega)
                  · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 14315; omega)
          · 
            by_cases h49 : i < 14321
            · 
              by_cases h50 : i < 14318
              · 
                by_cases h51 : i < 14316
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 14316; omega)
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 14318; omega)
              · 
                by_cases h52 : i < 14320
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 14320; omega)
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 14321; omega)
            · 
              by_cases h53 : i < 14324
              · 
                by_cases h54 : i < 14322
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 14322; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 14324; omega)
              · 
                by_cases h55 : i < 14326
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 14326; omega)
                · 
                  by_cases h56 : i < 14328
                  · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 14328; omega)
                  · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 14329; omega)
        · 
          by_cases h57 : i < 14338
          · 
            by_cases h58 : i < 14333
            · 
              by_cases h59 : i < 14331
              · 
                by_cases h60 : i < 14330
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 14330; omega)
                · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 14331; omega)
              · 
                by_cases h61 : i < 14332
                · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 14332; omega)
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 14333; omega)
            · 
              by_cases h62 : i < 14335
              · 
                by_cases h63 : i < 14334
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 14334; omega)
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 14335; omega)
              · 
                by_cases h64 : i < 14336
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 14336; omega)
                · 
                  by_cases h65 : i < 14337
                  · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 14337; omega)
                  · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 14338; omega)
          · 
            by_cases h66 : i < 14346
            · 
              by_cases h67 : i < 14340
              · 
                by_cases h68 : i < 14339
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 14339; omega)
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 14340; omega)
              · 
                by_cases h69 : i < 14342
                · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 14342; omega)
                · 
                  by_cases h70 : i < 14344
                  · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 14344; omega)
                  · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 14346; omega)
            · 
              by_cases h71 : i < 14350
              · 
                by_cases h72 : i < 14348
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 14348; omega)
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 14350; omega)
              · 
                by_cases h73 : i < 14352
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 14352; omega)
                · 
                  by_cases h74 : i < 14353
                  · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 14353; omega)
                  · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 14354; omega)
    · 
      by_cases h75 : i < 14409
      · 
        by_cases h76 : i < 14373
        · 
          by_cases h77 : i < 14364
          · 
            by_cases h78 : i < 14358
            · 
              by_cases h79 : i < 14356
              · 
                by_cases h80 : i < 14355
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 14355; omega)
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 14356; omega)
              · 
                by_cases h81 : i < 14357
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 14357; omega)
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 14358; omega)
            · 
              by_cases h82 : i < 14361
              · 
                by_cases h83 : i < 14360
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 14360; omega)
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 14361; omega)
              · 
                by_cases h84 : i < 14362
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 14362; omega)
                · 
                  by_cases h85 : i < 14363
                  · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 14363; omega)
                  · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 14364; omega)
          · 
            by_cases h86 : i < 14368
            · 
              by_cases h87 : i < 14366
              · 
                by_cases h88 : i < 14365
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 14365; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 14366; omega)
              · 
                by_cases h89 : i < 14367
                · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 14367; omega)
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 14368; omega)
            · 
              by_cases h90 : i < 14370
              · 
                by_cases h91 : i < 14369
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 14369; omega)
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 14370; omega)
              · 
                by_cases h92 : i < 14371
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 14371; omega)
                · 
                  by_cases h93 : i < 14372
                  · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 14372; omega)
                  · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 14373; omega)
        · 
          by_cases h94 : i < 14389
          · 
            by_cases h95 : i < 14378
            · 
              by_cases h96 : i < 14375
              · 
                by_cases h97 : i < 14374
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 14374; omega)
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 14375; omega)
              · 
                by_cases h98 : i < 14376
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 14376; omega)
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 14378; omega)
            · 
              by_cases h99 : i < 14382
              · 
                by_cases h100 : i < 14380
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 14380; omega)
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 14382; omega)
              · 
                by_cases h101 : i < 14384
                · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 14384; omega)
                · 
                  by_cases h102 : i < 14387
                  · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 14387; omega)
                  · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 14389; omega)
          · 
            by_cases h103 : i < 14399
            · 
              by_cases h104 : i < 14393
              · 
                by_cases h105 : i < 14391
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 14391; omega)
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 14393; omega)
              · 
                by_cases h106 : i < 14395
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 14395; omega)
                · 
                  by_cases h107 : i < 14397
                  · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 14397; omega)
                  · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 14399; omega)
            · 
              by_cases h108 : i < 14403
              · 
                by_cases h109 : i < 14401
                · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 14401; omega)
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 14403; omega)
              · 
                by_cases h110 : i < 14405
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 14405; omega)
                · 
                  by_cases h111 : i < 14407
                  · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 14407; omega)
                  · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 14409; omega)
      · 
        by_cases h112 : i < 14445
        · 
          by_cases h113 : i < 14428
          · 
            by_cases h114 : i < 14417
            · 
              by_cases h115 : i < 14413
              · 
                by_cases h116 : i < 14411
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 14411; omega)
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 14413; omega)
              · 
                by_cases h117 : i < 14415
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 14415; omega)
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 14417; omega)
            · 
              by_cases h118 : i < 14421
              · 
                by_cases h119 : i < 14419
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 14419; omega)
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 14421; omega)
              · 
                by_cases h120 : i < 14424
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 14424; omega)
                · 
                  by_cases h121 : i < 14426
                  · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 14426; omega)
                  · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 14428; omega)
          · 
            by_cases h122 : i < 14436
            · 
              by_cases h123 : i < 14432
              · 
                by_cases h124 : i < 14430
                · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 14430; omega)
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 14432; omega)
              · 
                by_cases h125 : i < 14434
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 14434; omega)
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 14436; omega)
            · 
              by_cases h126 : i < 14439
              · 
                by_cases h127 : i < 14438
                · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 14438; omega)
                · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 14439; omega)
              · 
                by_cases h128 : i < 14441
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 14441; omega)
                · 
                  by_cases h129 : i < 14443
                  · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 14443; omega)
                  · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 14445; omega)
        · 
          by_cases h130 : i < 14466
          · 
            by_cases h131 : i < 14454
            · 
              by_cases h132 : i < 14449
              · 
                by_cases h133 : i < 14447
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 14447; omega)
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 14449; omega)
              · 
                by_cases h134 : i < 14451
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 14451; omega)
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 14454; omega)
            · 
              by_cases h135 : i < 14460
              · 
                by_cases h136 : i < 14457
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 14457; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 14460; omega)
              · 
                by_cases h137 : i < 14463
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 14463; omega)
                · 
                  by_cases h138 : i < 14465
                  · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 14465; omega)
                  · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 14466; omega)
          · 
            by_cases h139 : i < 14475
            · 
              by_cases h140 : i < 14469
              · 
                by_cases h141 : i < 14467
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 14467; omega)
                · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 14469; omega)
              · 
                by_cases h142 : i < 14471
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 14471; omega)
                · 
                  by_cases h143 : i < 14473
                  · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 14473; omega)
                  · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 14475; omega)
            · 
              by_cases h144 : i < 14480
              · 
                by_cases h145 : i < 14477
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 14477; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 14480; omega)
              · 
                by_cases h146 : i < 14482
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 14482; omega)
                · 
                  by_cases h147 : i < 14484
                  · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 14484; omega)
                  · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 14486; omega)
  · 
    by_cases h148 : i < 14591
    · 
      by_cases h149 : i < 14536
      · 
        by_cases h150 : i < 14512
        · 
          by_cases h151 : i < 14503
          · 
            by_cases h152 : i < 14494
            · 
              by_cases h153 : i < 14490
              · 
                by_cases h154 : i < 14488
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 14488; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 14490; omega)
              · 
                by_cases h155 : i < 14492
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 14492; omega)
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 14494; omega)
            · 
              by_cases h156 : i < 14498
              · 
                by_cases h157 : i < 14496
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 14496; omega)
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 14498; omega)
              · 
                by_cases h158 : i < 14500
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 14500; omega)
                · 
                  by_cases h159 : i < 14502
                  · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 14502; omega)
                  · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 14503; omega)
          · 
            by_cases h160 : i < 14507
            · 
              by_cases h161 : i < 14505
              · 
                by_cases h162 : i < 14504
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 14504; omega)
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 14505; omega)
              · 
                by_cases h163 : i < 14506
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 14506; omega)
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 14507; omega)
            · 
              by_cases h164 : i < 14509
              · 
                by_cases h165 : i < 14508
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 14508; omega)
                · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 14509; omega)
              · 
                by_cases h166 : i < 14510
                · exact (by omega : 14509 = i) ▸ st_14509_ok
                · 
                  by_cases h167 : i < 14511
                  · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 14511; omega)
                  · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 14512; omega)
        · 
          by_cases h168 : i < 14522
          · 
            by_cases h169 : i < 14517
            · 
              by_cases h170 : i < 14515
              · 
                by_cases h171 : i < 14514
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 14514; omega)
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 14515; omega)
              · 
                by_cases h172 : i < 14516
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 14516; omega)
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 14517; omega)
            · 
              by_cases h173 : i < 14519
              · 
                by_cases h174 : i < 14518
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 14518; omega)
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 14519; omega)
              · 
                by_cases h175 : i < 14520
                · exact (by omega : 14519 = i) ▸ st_14519_ok
                · 
                  by_cases h176 : i < 14521
                  · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 14521; omega)
                  · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 14522; omega)
          · 
            by_cases h177 : i < 14529
            · 
              by_cases h178 : i < 14524
              · 
                by_cases h179 : i < 14523
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 14523; omega)
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 14524; omega)
              · 
                by_cases h180 : i < 14525
                · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 14525; omega)
                · 
                  by_cases h181 : i < 14527
                  · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 14527; omega)
                  · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 14529; omega)
            · 
              by_cases h182 : i < 14531
              · 
                by_cases h183 : i < 14530
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 14530; omega)
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 14531; omega)
              · 
                by_cases h184 : i < 14532
                · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 14532; omega)
                · 
                  by_cases h185 : i < 14534
                  · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 14534; omega)
                  · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 14536; omega)
      · 
        by_cases h186 : i < 14571
        · 
          by_cases h187 : i < 14554
          · 
            by_cases h188 : i < 14544
            · 
              by_cases h189 : i < 14540
              · 
                by_cases h190 : i < 14538
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 14538; omega)
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 14540; omega)
              · 
                by_cases h191 : i < 14542
                · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 14542; omega)
                · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 14544; omega)
            · 
              by_cases h192 : i < 14548
              · 
                by_cases h193 : i < 14546
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 14546; omega)
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 14548; omega)
              · 
                by_cases h194 : i < 14550
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 14550; omega)
                · 
                  by_cases h195 : i < 14552
                  · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 14552; omega)
                  · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 14554; omega)
          · 
            by_cases h196 : i < 14562
            · 
              by_cases h197 : i < 14558
              · 
                by_cases h198 : i < 14556
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 14556; omega)
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 14558; omega)
              · 
                by_cases h199 : i < 14560
                · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 14560; omega)
                · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 14562; omega)
            · 
              by_cases h200 : i < 14565
              · 
                by_cases h201 : i < 14564
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 14564; omega)
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 14565; omega)
              · 
                by_cases h202 : i < 14567
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 14567; omega)
                · 
                  by_cases h203 : i < 14569
                  · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 14569; omega)
                  · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 14571; omega)
        · 
          by_cases h204 : i < 14581
          · 
            by_cases h205 : i < 14576
            · 
              by_cases h206 : i < 14574
              · 
                by_cases h207 : i < 14572
                · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 14572; omega)
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 14574; omega)
              · 
                by_cases h208 : i < 14575
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 14575; omega)
                · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 14576; omega)
            · 
              by_cases h209 : i < 14578
              · 
                by_cases h210 : i < 14577
                · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 14577; omega)
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 14578; omega)
              · 
                by_cases h211 : i < 14579
                · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 14579; omega)
                · 
                  by_cases h212 : i < 14580
                  · exact nar_step_of_checkSlice sl207_ok i (by omega) (by change i < 14580; omega)
                  · exact nar_step_of_checkSlice sl208_ok i (by omega) (by change i < 14581; omega)
          · 
            by_cases h213 : i < 14586
            · 
              by_cases h214 : i < 14583
              · 
                by_cases h215 : i < 14582
                · exact nar_step_of_checkSlice sl209_ok i (by omega) (by change i < 14582; omega)
                · exact nar_step_of_checkSlice sl210_ok i (by omega) (by change i < 14583; omega)
              · 
                by_cases h216 : i < 14584
                · exact nar_step_of_checkSlice sl211_ok i (by omega) (by change i < 14584; omega)
                · 
                  by_cases h217 : i < 14585
                  · exact nar_step_of_checkSlice sl212_ok i (by omega) (by change i < 14585; omega)
                  · exact nar_step_of_checkSlice sl213_ok i (by omega) (by change i < 14586; omega)
            · 
              by_cases h218 : i < 14588
              · 
                by_cases h219 : i < 14587
                · exact nar_step_of_checkSlice sl214_ok i (by omega) (by change i < 14587; omega)
                · exact nar_step_of_checkSlice sl215_ok i (by omega) (by change i < 14588; omega)
              · 
                by_cases h220 : i < 14589
                · exact nar_step_of_checkSlice sl216_ok i (by omega) (by change i < 14589; omega)
                · 
                  by_cases h221 : i < 14590
                  · exact nar_step_of_checkSlice sl217_ok i (by omega) (by change i < 14590; omega)
                  · exact nar_step_of_checkSlice sl218_ok i (by omega) (by change i < 14591; omega)
    · 
      by_cases h222 : i < 14633
      · 
        by_cases h223 : i < 14609
        · 
          by_cases h224 : i < 14600
          · 
            by_cases h225 : i < 14595
            · 
              by_cases h226 : i < 14593
              · 
                by_cases h227 : i < 14592
                · exact nar_step_of_checkSlice sl219_ok i (by omega) (by change i < 14592; omega)
                · exact nar_step_of_checkSlice sl220_ok i (by omega) (by change i < 14593; omega)
              · 
                by_cases h228 : i < 14594
                · exact (by omega : 14593 = i) ▸ st_14593_ok
                · exact nar_step_of_checkSlice sl221_ok i (by omega) (by change i < 14595; omega)
            · 
              by_cases h229 : i < 14597
              · 
                by_cases h230 : i < 14596
                · exact nar_step_of_checkSlice sl222_ok i (by omega) (by change i < 14596; omega)
                · exact nar_step_of_checkSlice sl223_ok i (by omega) (by change i < 14597; omega)
              · 
                by_cases h231 : i < 14598
                · exact nar_step_of_checkSlice sl224_ok i (by omega) (by change i < 14598; omega)
                · 
                  by_cases h232 : i < 14599
                  · exact nar_step_of_checkSlice sl225_ok i (by omega) (by change i < 14599; omega)
                  · exact (by omega : 14599 = i) ▸ st_14599_ok
          · 
            by_cases h233 : i < 14604
            · 
              by_cases h234 : i < 14602
              · 
                by_cases h235 : i < 14601
                · exact nar_step_of_checkSlice sl226_ok i (by omega) (by change i < 14601; omega)
                · exact nar_step_of_checkSlice sl227_ok i (by omega) (by change i < 14602; omega)
              · 
                by_cases h236 : i < 14603
                · exact nar_step_of_checkSlice sl228_ok i (by omega) (by change i < 14603; omega)
                · exact nar_step_of_checkSlice sl229_ok i (by omega) (by change i < 14604; omega)
            · 
              by_cases h237 : i < 14606
              · 
                by_cases h238 : i < 14605
                · exact nar_step_of_checkSlice sl230_ok i (by omega) (by change i < 14605; omega)
                · exact nar_step_of_checkSlice sl231_ok i (by omega) (by change i < 14606; omega)
              · 
                by_cases h239 : i < 14607
                · exact nar_step_of_checkSlice sl232_ok i (by omega) (by change i < 14607; omega)
                · 
                  by_cases h240 : i < 14608
                  · exact nar_step_of_checkSlice sl233_ok i (by omega) (by change i < 14608; omega)
                  · exact nar_step_of_checkSlice sl234_ok i (by omega) (by change i < 14609; omega)
        · 
          by_cases h241 : i < 14620
          · 
            by_cases h242 : i < 14613
            · 
              by_cases h243 : i < 14611
              · 
                by_cases h244 : i < 14610
                · exact nar_step_of_checkSlice sl235_ok i (by omega) (by change i < 14610; omega)
                · exact nar_step_of_checkSlice sl236_ok i (by omega) (by change i < 14611; omega)
              · 
                by_cases h245 : i < 14612
                · exact nar_step_of_checkSlice sl237_ok i (by omega) (by change i < 14612; omega)
                · exact nar_step_of_checkSlice sl238_ok i (by omega) (by change i < 14613; omega)
            · 
              by_cases h246 : i < 14615
              · 
                by_cases h247 : i < 14614
                · exact nar_step_of_checkSlice sl239_ok i (by omega) (by change i < 14614; omega)
                · exact nar_step_of_checkSlice sl240_ok i (by omega) (by change i < 14615; omega)
              · 
                by_cases h248 : i < 14616
                · exact nar_step_of_checkSlice sl241_ok i (by omega) (by change i < 14616; omega)
                · 
                  by_cases h249 : i < 14618
                  · exact nar_step_of_checkSlice sl242_ok i (by omega) (by change i < 14618; omega)
                  · exact nar_step_of_checkSlice sl243_ok i (by omega) (by change i < 14620; omega)
          · 
            by_cases h250 : i < 14626
            · 
              by_cases h251 : i < 14622
              · 
                by_cases h252 : i < 14621
                · exact nar_step_of_checkSlice sl244_ok i (by omega) (by change i < 14621; omega)
                · exact nar_step_of_checkSlice sl245_ok i (by omega) (by change i < 14622; omega)
              · 
                by_cases h253 : i < 14623
                · exact nar_step_of_checkSlice sl246_ok i (by omega) (by change i < 14623; omega)
                · 
                  by_cases h254 : i < 14625
                  · exact nar_step_of_checkSlice sl247_ok i (by omega) (by change i < 14625; omega)
                  · exact nar_step_of_checkSlice sl248_ok i (by omega) (by change i < 14626; omega)
            · 
              by_cases h255 : i < 14630
              · 
                by_cases h256 : i < 14628
                · exact nar_step_of_checkSlice sl249_ok i (by omega) (by change i < 14628; omega)
                · exact nar_step_of_checkSlice sl250_ok i (by omega) (by change i < 14630; omega)
              · 
                by_cases h257 : i < 14631
                · exact nar_step_of_checkSlice sl251_ok i (by omega) (by change i < 14631; omega)
                · 
                  by_cases h258 : i < 14632
                  · exact nar_step_of_checkSlice sl252_ok i (by omega) (by change i < 14632; omega)
                  · exact nar_step_of_checkSlice sl253_ok i (by omega) (by change i < 14633; omega)
      · 
        by_cases h259 : i < 14653
        · 
          by_cases h260 : i < 14644
          · 
            by_cases h261 : i < 14639
            · 
              by_cases h262 : i < 14635
              · 
                by_cases h263 : i < 14634
                · exact nar_step_of_checkSlice sl254_ok i (by omega) (by change i < 14634; omega)
                · exact nar_step_of_checkSlice sl255_ok i (by omega) (by change i < 14635; omega)
              · 
                by_cases h264 : i < 14637
                · exact nar_step_of_checkSlice sl256_ok i (by omega) (by change i < 14637; omega)
                · exact nar_step_of_checkSlice sl257_ok i (by omega) (by change i < 14639; omega)
            · 
              by_cases h265 : i < 14641
              · 
                by_cases h266 : i < 14640
                · exact nar_step_of_checkSlice sl258_ok i (by omega) (by change i < 14640; omega)
                · exact nar_step_of_checkSlice sl259_ok i (by omega) (by change i < 14641; omega)
              · 
                by_cases h267 : i < 14642
                · exact nar_step_of_checkSlice sl260_ok i (by omega) (by change i < 14642; omega)
                · 
                  by_cases h268 : i < 14643
                  · exact nar_step_of_checkSlice sl261_ok i (by omega) (by change i < 14643; omega)
                  · exact nar_step_of_checkSlice sl262_ok i (by omega) (by change i < 14644; omega)
          · 
            by_cases h269 : i < 14648
            · 
              by_cases h270 : i < 14646
              · 
                by_cases h271 : i < 14645
                · exact nar_step_of_checkSlice sl263_ok i (by omega) (by change i < 14645; omega)
                · exact nar_step_of_checkSlice sl264_ok i (by omega) (by change i < 14646; omega)
              · 
                by_cases h272 : i < 14647
                · exact nar_step_of_checkSlice sl265_ok i (by omega) (by change i < 14647; omega)
                · exact nar_step_of_checkSlice sl266_ok i (by omega) (by change i < 14648; omega)
            · 
              by_cases h273 : i < 14650
              · 
                by_cases h274 : i < 14649
                · exact (by omega : 14648 = i) ▸ st_14648_ok
                · exact (by omega : 14649 = i) ▸ st_14649_ok
              · 
                by_cases h275 : i < 14651
                · exact nar_step_of_checkSlice sl267_ok i (by omega) (by change i < 14651; omega)
                · 
                  by_cases h276 : i < 14652
                  · exact (by omega : 14651 = i) ▸ st_14651_ok
                  · exact (by omega : 14652 = i) ▸ st_14652_ok
        · 
          by_cases h277 : i < 14662
          · 
            by_cases h278 : i < 14657
            · 
              by_cases h279 : i < 14655
              · 
                by_cases h280 : i < 14654
                · exact nar_step_of_checkSlice sl268_ok i (by omega) (by change i < 14654; omega)
                · exact (by omega : 14654 = i) ▸ st_14654_ok
              · 
                by_cases h281 : i < 14656
                · exact nar_step_of_checkSlice sl269_ok i (by omega) (by change i < 14656; omega)
                · exact nar_step_of_checkSlice sl270_ok i (by omega) (by change i < 14657; omega)
            · 
              by_cases h282 : i < 14659
              · 
                by_cases h283 : i < 14658
                · exact nar_step_of_checkSlice sl271_ok i (by omega) (by change i < 14658; omega)
                · exact nar_step_of_checkSlice sl272_ok i (by omega) (by change i < 14659; omega)
              · 
                by_cases h284 : i < 14660
                · exact (by omega : 14659 = i) ▸ st_14659_ok
                · 
                  by_cases h285 : i < 14661
                  · exact (by omega : 14660 = i) ▸ st_14660_ok
                  · exact nar_step_of_checkSlice sl273_ok i (by omega) (by change i < 14662; omega)
          · 
            by_cases h286 : i < 14667
            · 
              by_cases h287 : i < 14664
              · 
                by_cases h288 : i < 14663
                · exact nar_step_of_checkSlice sl274_ok i (by omega) (by change i < 14663; omega)
                · exact nar_step_of_checkSlice sl275_ok i (by omega) (by change i < 14664; omega)
              · 
                by_cases h289 : i < 14665
                · exact (by omega : 14664 = i) ▸ st_14664_ok
                · 
                  by_cases h290 : i < 14666
                  · exact (by omega : 14665 = i) ▸ st_14665_ok
                  · exact (by omega : 14666 = i) ▸ st_14666_ok
            · 
              by_cases h291 : i < 14669
              · 
                by_cases h292 : i < 14668
                · exact (by omega : 14667 = i) ▸ st_14667_ok
                · exact (by omega : 14668 = i) ▸ st_14668_ok
              · 
                by_cases h293 : i < 14670
                · exact (by omega : 14669 = i) ▸ st_14669_ok
                · 
                  by_cases h294 : i < 14671
                  · exact (by omega : 14670 = i) ▸ st_14670_ok
                  · exact (by omega : 14671 = i) ▸ st_14671_ok

end NarP31

end XYXAvoid
