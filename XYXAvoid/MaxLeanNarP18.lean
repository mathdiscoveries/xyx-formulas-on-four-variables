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
# Shared Narayana Library Verification Part 18 (states 9000..9499)
-/

@[expose] public section

namespace XYXAvoid

section NarP18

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
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7]))) (DG 5 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8]))) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0)))))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6)) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 3091 1 2 0 0 [3,5,4,6,8,7])) (DG 5 1)) (DG 5 0))) (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8])) (DG 7 0)) (DG 5 0))))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)))))) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (SB (SW 42 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3202 2 1 0 0 [6,8,7,4,0,3])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 5967 2 1 0 0 [6,8,7,5,4,0,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0))
]
private theorem sl0_ok : checkNarSlice certNarTbl 9000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 8773 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 8777 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 8774 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DR 7) (DN (SW 8775 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 7) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DG 8 0) (DN (SW 8776 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 9003 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8777 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (DN (SW 1432 0 1 0 0 [0,7,3,2,4,6])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DN (SW 8774 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (DN (SW 1932 0 1 0 0 [6,0,1,3,2,7,4,5])))))))) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 8776 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DN (SW 1482 0 1 0 0 [7,0,3,2,5,6])))))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 8776 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)))))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (DN (SW 1808 0 1 0 0 [6,0,1,3,2,7,5])))))))) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 9008 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 8690 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 8682 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 7) (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 6) (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0))))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8690 2 0 1 0 [7,8,0,3,1,2,4,6,5])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8682 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 9012 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0))))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 7) (DN (SW 8770 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DR 6) (DN (SW 8769 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 7) (DN (SW 8771 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (BP 2 (DR 6) (DN (SW 8772 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 9018 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (DG 5 0) (BP 2 (DR 6) (DN (SW 8778 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 6) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 3) (BS 2 (BP 2 (DR 6) (DN (SW 6762 2 0 1 0 [6,8,7,0,1,2,3,5,4]))) (DG 5 0))))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 5970 2 0 1 0 [5,8,6,7,0,1,2,4]))) (DG 4 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 5970 2 0 1 0 [5,8,6,7,0,1,2,4])) (DG 4 1)) (DG 4 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8776 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 2 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DN (SW 1482 0 1 0 0 [7,0,3,2,5,6])) (DG 2 1))))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (DG 3 0) (BP 2 (DN (SW 1808 0 2 0 0 [4,0,1,2,3,5,7])) (DG 3 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 9024 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 7) (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5]))) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DR 6) (DN (SW 1784 2 0 0 0 [5,6,4,0,3,1,2]))) (DG 3 0)))))) (DF 2)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DR 5) (DG 7 0)) (DG 3 0)))))) (DF 2)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8691 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1784 2 0 0 0 [5,6,4,0,3,1,2])) (DG 3 1)) (DG 3 0)))))) (DF 2)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8683 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4393 1 0 2 0 [4,5,0,1,3,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [1,5,6])) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 9029 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 8340 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 2 0 0 0 [1,6]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 7 0) (DN (SW 8353 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DN (SW 49 2 0 0 0 [1,6]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 8681 1 2 0 0 [4,6,5,7,8,0,2,3,1]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 169 1 0 0 0 [0,2,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1]))) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0))
]
private theorem sl7_ok : checkNarSlice certNarTbl 9034 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 8750 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 49 1 0 0 0 [0,3]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8340 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8353 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8681 1 2 0 0 [4,6,5,7,8,0,2,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl8_ok : checkNarSlice certNarTbl 9038 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 8681 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8353 2 0 1 0 [7,8,0,3,1,2,6,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8750 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl9_ok : checkNarSlice certNarTbl 9042 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8340 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 5967 2 1 0 0 [6,8,7,5,4,0,3,1])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 2 0 0 0 [1,4,6])) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DN (SW 8750 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 5809 1 2 0 0 [4,6,5,7,8,0,3,1]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 2 0 0 0 [1,5,6])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4483 1 2 0 0 [4,5,6,8,0,2,1]))) (DG 3 0))) (DG 2 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 9046 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 4483 1 2 0 0 [4,5,6,7,0,2,1]))) (DG 3 0))) (DG 2 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [0,2,3])) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8])) (DG 7 0)) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8]))) (DG 5 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0))) (DL 0)))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8340 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl11_ok : checkNarSlice certNarTbl 9051 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8353 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 49 2 0 0 0 [1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8681 1 2 0 0 [4,6,5,7,8,0,2,3,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,2,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5967 1 2 0 0 [4,5,6,8,7,0,2,1])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 159 1 0 0 0 [0,2,3])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8750 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1052 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 9055 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8])) (DG 7 0)) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 169 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 7)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 4394 1 0 2 0 [3,4,0,1,6,7,8]))) (DG 5 0)) (DG 2 1)) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 169 1 0 0 0 [0,1,2]))) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 6850 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 777 1 2 0 0 [0,3,4,1]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 1) (DN (SW 4499 0 2 1 0 [0,1,3,2,6,8,7]))) (DG 3 0))) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 121 2 0 0 0 [1,4,6])) (DF 0) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 9059 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 6850 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 873 1 2 0 0 [2,0,3,4,1]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 6 1) (DN (SW 8768 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 1) (DN (SW 777 1 2 0 0 [0,3,4,1]))) (DL 1))) (DL 0)))) (DF 0) (DF 0)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (BS 2 (BP 2 (DG 6 1) (DN (SW 5982 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 3 0))) (DG 2 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 977 1 2 0 0 [0,3,4,1,6])) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 1) (DN (SW 4869 1 0 2 0 [3,4,0,2,1,6,7,8]))) (DG 5 0))) (DG 2 0))))) (DF 6) (DF 5) (DF 5) (DF 7) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 126 1 0 0 0 [0,1,2])) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 9063 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8])) (DG 6 0)) (DL 5))) (DL 2))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1])) (DG 4 0)) (DL 3))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DR 5) (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8]))) (DL 5))) (DL 2))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1]))) (DL 3))) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8])) (DG 6 0)) (DL 5)) (DG 3 0)) (DL 2))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1])) (DG 4 0)) (DL 3)) (DG 1 0)) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 4394 1 0 2 0 [2,3,0,1,5,6,8]))) (DL 5)) (DG 3 0)) (DL 2))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 1847 2 1 0 0 [3,6,4,5,0,2,1]))) (DL 3)) (DG 1 0)) (DL 0)))) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl15_ok : checkNarSlice certNarTbl 9067 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 5968 2 0 1 0 [5,8,6,7,0,2,1,4]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 5968 2 0 1 0 [5,8,6,7,0,2,1,4])) (DG 2 1)) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (BP 2 (DR 5) (DN (SW 5494 0 2 1 0 [0,2,1,5,6,8,7,4]))) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8639 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8640 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8641 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl16_ok : checkNarSlice certNarTbl 9071 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8642 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8643 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8644 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8645 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1559 0 1 0 0 [6,2,1,7,3,5])) (DG 4 0)) (DG 1 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8646 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 3 0)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl17_ok : checkNarSlice certNarTbl 9077 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8647 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8648 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1560 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4176 0 1 2 0 [0,1,2,3,4,5,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8651 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 5 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 4533 2 0 1 0 [7,8,3,2,6,4,5])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5941 0 1 2 0 [0,1,2,3,5,6,7,8])) (DG 3 1))) (DG 5 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2))
]
private theorem sl18_ok : checkNarSlice certNarTbl 9082 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 3283 2 1 0 0 [6,8,7,5,4,1])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 8652 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1))) (DG 5 0)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 49 1 0 0 0 [0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2611 0 1 2 0 [2,3,5,6,8])) (DG 3 1))) (DG 2 1)))) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 5947 0 1 2 0 [0,1,2,3,4,5,6,8])) (DG 3 1))) (DG 2 1)))))) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 203 1 0 0 0 [2,2,0,3])) (DR 1))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5549 0 1 2 0 [0,1,2,3,4,5,7,8]))) (DG 3 0))) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (SB (SW 91 0 0 0 0 [0,7,3])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (SB (SW 91 0 0 0 0 [0,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 1077 1 2 0 0 [0,2,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 9086 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 3091 0 2 1 0 [0,2,1,6,8,7]))) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4396 0 1 2 0 [0,1,4,5,6,7,8]))) (DG 2 0))))))) (SB (SW 168 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 3091 0 2 1 0 [0,2,1,6,8,7]))) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4396 0 1 2 0 [0,1,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3208 0 1 2 0 [0,1,4,6,7,8]))) (DG 2 0))))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 6) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6)) (DF 1) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 105 2 0 0 0 [4,5,7])) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3091 0 2 1 0 [0,2,1,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 4396 0 1 2 0 [0,1,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3208 0 1 2 0 [0,1,4,6,7,8])) (DG 5 1)) (DG 2 0))))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 159 2 0 0 0 [4,5,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1))
]
private theorem sl20_ok : checkNarSlice certNarTbl 9089 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8860 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 2 0)) (DG 4 0)) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8861 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0)) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8862 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 7669 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (BP 2 (DG 8 0) (DG 8 0))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 1561 0 1 0 0 [6,2,1,7,4,5])) (DR 3))) (DR 0))))) (DF 2) (DF 8) (DF 2)) (DF 1) (SB (SW 71 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 71 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl21_ok : checkNarSlice certNarTbl 9092 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3361 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 3404 1 0 2 0 [3,5,1,2,7,6])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3404 2 0 1 0 [6,7,2,1,5,3])) (DN (SW 3455 0 1 2 0 [1,2,3,5,6,7])))))) (DR 0)))) (DF 0) (SB (SW 1551 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (DL 6) (BP 2 (DN (SW 3403 1 0 2 0 [3,5,1,2,8,7])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3450 0 2 1 0 [2,1,7,8,3,5])) (DG 2 1))))) (DR 0)))) (DF 2) (SB (SW 53 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 53 2 0 0 0 [5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl22_ok : checkNarSlice certNarTbl 9096 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 7368 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 6123 2 1 0 0 [6,8,7,5,4,3,2,1])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 6123 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 2600 0 1 2 0 [1,2,3,5,8])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1605 1 0 0 0 [7,7,5,3,6,1,2])) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1605 1 2 0 0 [0,0,2,4,1,7,6])) (DR 1)) (BP 2 (DG 6 0) (DR 1))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1595 0 2 0 0 [3,3,1,2,4,6,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3155 2 1 0 0 [6,8,7,5,4,1])) (DG 3 1)) (BP 2 (DN (SW 3282 2 1 0 0 [6,8,7,5,4,3])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3154 2 1 0 0 [6,8,7,5,4,0])) (DG 3 1)) (BP 2 (DN (SW 3282 2 1 0 0 [6,8,7,5,4,3])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 9098 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8078 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 4306 0 2 1 0 [0,3,2,7,8,4,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2475 0 1 2 0 [0,2,3,5,6])) (DG 3 1)) (BP 2 (DN (SW 2473 0 1 2 0 [0,2,3,5,8])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 53 0 0 0 0 [7,1])) (DF 3) (DF 8) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8071 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1)) (BP 2 (DN (SW 8054 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3160 2 1 0 0 [6,8,7,5,4,3])) (DG 3 1)) (BP 2 (DN (SW 2180 0 1 2 0 [0,2,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8076 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3160 0 1 2 0 [0,2,3,5,6,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 9101 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8075 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2474 0 1 2 0 [0,2,3,5,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8072 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DN (SW 8055 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3160 0 1 2 0 [0,2,3,5,6,8])) (DG 3 1)) (BP 2 (DN (SW 2180 0 1 2 0 [0,2,5,7])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8074 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3160 0 1 2 0 [0,2,3,5,6,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1082 0 1 0 0 [0,7,3,2,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 9104 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8073 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4305 0 1 2 0 [0,2,3,4,5,6,7])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1081 0 1 0 0 [0,6,3,2,7])) (DG 2 1)) (BP 1 (DN (SW 732 0 1 0 0 [6,7,4,5])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 53 0 0 0 0 [4,1])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8064 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 8050 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8049 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DN (SW 8092 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8065 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8051 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1929 0 1 0 0 [0,7,1,3,2,4,5,6])) (DG 2 1)) (BP 1 (DG 6 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 9107 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8066 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8052 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1469 0 1 0 0 [0,6,3,2,4,7])) (DG 2 1)) (BP 1 (DN (SW 1084 0 1 0 0 [0,6,3,2,4])) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8067 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8053 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8068 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 9110 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8069 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1471 0 1 0 0 [0,7,3,2,5,6])) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1470 0 2 0 0 [0,4,2,3,5,7])) (DG 3 1)) (BP 2 (DG 7 0) (DG 3 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 7) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8070 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (BP 2 (DG 8 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 5 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8077 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DG 8 0) (DG 5 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 9113 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8087 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DN (SW 2475 0 2 1 0 [0,2,1,8,7])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2475 0 1 2 0 [0,1,2,4,5])) (DG 2 1)) (BP 2 (DN (SW 2473 0 1 2 0 [0,1,2,4,8])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9074 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (BP 2 (DN (SW 4530 0 2 1 0 [0,2,1,6,7,3,5])) (DG 5 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3284 0 2 1 0 [0,2,1,8,7,5])) (DG 5 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 4530 0 1 2 0 [0,1,2,3,5,6,7])) (DN (SW 3284 0 1 2 0 [0,1,2,4,5,7]))) (BP 2 (DN (SW 3361 1 2 0 0 [5,3,7,6,1,2])) (DG 8 0))) (DG 4 0))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 49 1 0 0 0 [7,4])) (DG 4 0))) (DR 0))))) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 49 2 0 0 0 [4,7])) (DR 4))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 7) (DF 2))) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 9116 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8084 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3160 0 1 2 0 [0,1,2,4,5,6])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4532 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 3285 0 2 1 0 [0,2,6,7,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1583 1 0 0 0 [7,5,3,6,1,2])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 53 2 0 0 0 [4,7])) (DF 1) (DF 4) (DF 1))
]
private theorem sl30_ok : checkNarSlice certNarTbl 9117 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8086 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 2 1)) (BP 2 (DN (SW 4532 2 1 0 0 [6,8,7,5,3,2,1])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 3160 0 1 2 0 [0,1,2,4,5,7])) (DG 2 1)) (BP 2 (DN (SW 2180 0 1 2 0 [0,1,4,6])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4532 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (BP 2 (DN (SW 6121 0 2 1 0 [0,2,1,7,8,3,5,4])) (DG 2 1))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3505 0 2 1 0 [0,2,1,7,8,3,5])) (DG 2 1)))) (BP 1 (BS 2 (BP 2 (DN (SW 2180 2 1 0 0 [6,8,4,0])) (DG 2 1)) (BP 2 (DN (SW 3403 1 0 2 0 [3,5,1,2,8,7])) (DG 2 1))) (DG 4 0))) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 203 0 0 0 0 [0,0,3,1])) (DG 2 1))) (DR 0))))) (DF 1) (DF 4) (DF 1)) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 9118 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8083 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4534 0 1 2 0 [0,1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1470 0 1 0 0 [0,6,2,1,7,4])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1470 0 2 0 0 [0,3,1,2,4,7])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8085 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 8082 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8082 1 0 2 0 [3,4,5,0,1,2,7,6,8])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 4531 0 1 2 0 [0,1,2,4,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1585 0 1 0 0 [6,2,1,7,4,5])) (DG 1 1)) (BP 1 (DG 5 0) (DG 1 1))) (DR 0)) (BP 0 (DG 2 0) (DR 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 9119 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8506 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8465 2 0 1 0 [6,7,8,0,3,1,2,4,5]))) (DG 3 0)) (DG 5 0))) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 176 0 0 0 0 [6,3,1])) (DG 5 0))) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1547 0 1 0 0 [6,3,1,2,7,4])) (DG 5 0))) (DG 1 0)) (DL 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 176 0 0 0 0 [4,2,1])) (DG 7 0)) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))) (DF 2)) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 176 1 0 0 0 [0,2,3])) (DG 5 0)) (DL 1)) (DG 2 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8506 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8465 1 0 2 0 [4,5,6,0,2,1,3,7,8])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 176 0 0 0 0 [7,3,1])) (DG 6 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 176 2 0 0 0 [1,5,6])) (DG 5 0)) (DL 1)) (DG 3 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (SB (SW 1573 0 2 0 0 [4,1,2,3,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1566 0 2 0 0 [0,1,3,5,6,7])))
]
private theorem sl33_ok : checkNarSlice certNarTbl 9121 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8466 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 175 0 0 0 0 [6,0,1])) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 175 2 0 0 0 [3,4,6])) (DG 6 0)) (DL 3)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 175 1 0 0 0 [0,1,2])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 9123 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DN (SW 6610 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 6610 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8463 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (SB (SW 1594 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1547 1 0 0 0 [7,5,4,3,6,1])) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DN (SW 1553 1 0 0 0 [7,5,3,6,1,2])) (DG 4 0)))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1547 1 2 0 0 [0,2,3,4,1,7])) (DN (SW 1553 1 2 0 0 [0,2,4,1,7,6]))) (DL 1)) (DG 3 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,6,7])) (DF 1))
]
private theorem sl35_ok : checkNarSlice certNarTbl 9124 sl35 = true := rfl

private def st_9125 : NState := [(NF [0] [] [0,1] [] 1 1),(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [1] [] [0,1] [] 1 1),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [2] [] [0,1] [] 1 1),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7)]
private def t1 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,7,8])) (DN (SW 6609 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6609 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 6644 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6609 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 6644 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6644 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 6510 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 1553 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 1553 1 0 0 0 [7,5,4,6,1,2])) (DN (SW 1565 0 1 0 0 [6,2,1,7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 1553 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,7,6,3,2,1])) (DN (SW 1565 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t1_ok : checkNarTree certNarTbl st_9125 1 t1 = true := rfl
private def t0 : NarTree := FR 0 t1 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 1553 1 2 0 0 [0,3,4,1,7,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,6,7,0,4,3])) (DN (SW 1565 1 2 0 0 [0,3,4,1,7,6]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t0_ok : checkNarTree certNarTbl st_9125 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_9125_ok : ∃ st tr, certNarTbl.get 9125 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9125) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def sl36 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6610 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6610 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8464 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1547 2 0 0 0 [4,6,7,5,3,2])) (DG 7 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1553 2 0 0 0 [4,6,5,3,2,1])) (DG 7 0)) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1547 2 1 0 0 [1,5,7,6,0,4])) (DG 7 0)) (DL 1)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [1,5,6,0,4,3])) (DG 7 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl36_ok : checkNarSlice certNarTbl 9126 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6468 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8461 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1514 2 0 0 0 [4,6,5,3,2,1])) (DG 6 0)) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DN (SW 1514 2 1 0 0 [1,5,6,0,4,3])) (DG 5 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,6,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 1595 0 1 0 0 [6,6,2,1,7,4,5]))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8454 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl37_ok : checkNarSlice certNarTbl 9127 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8232 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8225 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8212 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5713 2 0 1 0 [7,8,0,3,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1869 2 0 0 0 [6,5,7,4,3,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1822 1 2 0 0 [2,0,3,4,5,1,6]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 51 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1897 0 1 0 0 [0,7,1,3,2,4,5,6])))
]
private theorem sl38_ok : checkNarSlice certNarTbl 9129 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8234 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8229 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8214 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1688 0 2 0 0 [0,4,1,2,3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1495 1 2 0 0 [2,0,3,1,6,4]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 51 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8))
]
private theorem sl39_ok : checkNarSlice certNarTbl 9130 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8235 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5737 1 2 0 0 [4,5,6,7,8,0,2,1]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5750 0 1 2 0 [0,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 1092 0 1 0 0 [0,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 172 2 0 0 0 [5,4,6]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 172 1 0 0 0 [2,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [5,1,6]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8232 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8212 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1822 1 2 0 0 [2,0,3,4,5,1,6]))) (DL 1))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1898 0 1 0 0 [0,7,1,3,2,4,5,6]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1869 2 0 0 0 [6,5,7,4,3,1,2])))
]
private theorem sl40_ok : checkNarSlice certNarTbl 9131 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8234 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8214 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1495 1 2 0 0 [2,0,3,1,6,4]))) (DL 1))) (DL 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1688 0 2 0 0 [0,4,1,2,3,7,6]))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8235 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5750 0 1 2 0 [0,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 172 1 0 0 0 [2,0,3]))) (DL 1))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8236 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,6]))) (DL 1))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl41_ok : checkNarSlice certNarTbl 9133 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 8235 2 0 1 0 [5,8,6,7,0,1,2,3,4]))) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 5737 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DL 5))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 172 1 0 0 0 [1,0,2]))) (DL 3))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 1090 0 2 0 0 [0,1,3,6,7]))) (DG 3 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1389 2 0 0 0 [4,5,7,6,0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 0 0 0 0 [0,6,3]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [4,1,5])))
]
private theorem sl42_ok : checkNarSlice certNarTbl 9136 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 8235 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 5737 2 0 1 0 [6,8,7,0,1,2,5,4]))) (DG 5 0))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 8147 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 1092 2 0 0 0 [6,8,7,0,1]))) (DG 5 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1827 1 2 0 0 [0,2,1,3,4,6,5])) (DN (SW 51 2 0 0 0 [4,5]))) (DG 3 0))) (DL 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 172 0 0 0 0 [0,6,1]))) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 170 0 0 0 0 [0,6,1]))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 8235 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 8147 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1827 1 2 0 0 [0,2,1,3,4,6,5]))) (DG 3 0))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl43_ok : checkNarSlice certNarTbl 9138 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 8235 2 1 0 0 [5,8,7,6,2,4,3,0,1])) (DN (SW 5750 2 1 0 0 [5,7,6,2,4,3,0,1]))) (DL 5))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 8147 2 1 0 0 [5,8,7,6,2,4,3,0,1])) (DN (SW 1092 2 0 0 0 [5,8,6,0,1]))) (DL 5))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1827 2 1 0 0 [3,6,4,5,0,2,1])) (DN (SW 51 2 0 0 0 [3,4]))) (DL 3))) (DL 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DN (SW 172 0 0 0 0 [0,5,1]))) (DL 2)) (BS 1 (BP 1 (DR 2) (DN (SW 172 1 0 0 0 [2,6,4]))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl44_ok : checkNarSlice certNarTbl 9140 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8232 2 0 1 0 [5,8,6,7,0,2,1,3,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8228 1 2 0 0 [3,4,5,7,8,6,0,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8386 2 1 0 0 [5,8,7,6,3,4,0,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8227 0 2 1 0 [0,2,1,5,6,8,7,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1952 0 2 0 0 [0,1,2,4,3,5,7,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 172 2 0 0 0 [4,3,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 51 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1899 1 2 0 0 [0,0,3,4,1,6,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [4,1,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 172 2 0 0 0 [4,1,7]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl45_ok : checkNarSlice certNarTbl 9141 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8232 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 8212 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8228 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5713 2 1 0 0 [6,8,2,5,4,3,0,1]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1898 1 2 0 0 [0,0,3,2,4,5,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 172 1 0 0 0 [1,0,3]))) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 51 1 0 0 0 [1,2]))) (DG 4 0))) (DL 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 1822 2 0 0 0 [4,3,6,5,0,2,1]))) (DL 3)) (BS 2 (BP 2 (DR 3) (DN (SW 51 0 0 0 0 [0,1]))) (DL 3))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1955 0 1 0 0 [0,6,1,2,7,3,4,5]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8232 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8386 1 2 0 0 [3,5,6,4,7,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1953 1 2 0 0 [2,0,4,3,5,6,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 172 1 0 0 0 [2,0,4]))) (DL 1))) (DL 0))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1952 0 1 0 0 [0,2,1,3,7,4,5,6]))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl46_ok : checkNarSlice certNarTbl 9142 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8234 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8148 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8229 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8155 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1867 1 2 0 0 [1,0,3,2,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 172 1 0 0 0 [1,0,3])) (DN (SW 172 1 0 0 0 [1,0,3]))) (DG 4 0))) (DL 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 172 1 0 0 0 [2,7,4]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 172 1 0 0 0 [2,7,4]))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8232 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8228 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1954 1 2 0 0 [1,0,3,2,4,5,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 172 1 0 0 0 [1,0,3]))) (DG 4 0))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1899 0 1 0 0 [0,6,1,2,7,3,4,5]))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl47_ok : checkNarSlice certNarTbl 9144 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8234 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8229 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1868 1 2 0 0 [1,0,3,2,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 172 1 0 0 0 [1,0,3]))) (DG 4 0))) (DL 0))))) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8149 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8150 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 8249 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 172 0 0 0 0 [0,7,1])) (DN (SW 172 0 0 0 0 [0,7,1]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 172 0 0 0 0 [0,4,1])) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl48_ok : checkNarSlice certNarTbl 9146 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8234 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8148 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1867 0 1 0 0 [0,7,1,3,2,5,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8150 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8149 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl49_ok : checkNarSlice certNarTbl 9148 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8232 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1954 0 1 0 0 [0,7,1,3,2,4,5,6]))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1953 0 2 0 0 [0,4,1,2,3,6,5,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8234 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1868 0 2 0 0 [0,4,1,2,3,7,6]))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8235 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 9151 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8234 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8148 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 8214 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8220 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 172 1 0 0 0 [2,7,4])) (DN (SW 51 1 0 0 0 [2,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1495 0 2 0 0 [0,2,1,3,6,5])) (DN (SW 179 2 0 0 0 [3,6,5]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1687 1 2 0 0 [0,0,3,2,4,7,5]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DR 6) (DN (SW 779 2 1 0 0 [6,8,7,5]))) (DG 5 0)) (DG 4 0)))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (SB (SW 105 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 6) (DN (SW 1132 2 1 0 0 [6,8,7,5,4]))) (DG 5 0))))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [3,0,1])) (DF 2) (DF 2))
]
private theorem sl51_ok : checkNarSlice certNarTbl 9155 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8263 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8281 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8282 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 8304 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1941 0 1 0 0 [0,7,1,3,2,4,5,6])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1940 0 2 0 0 [0,4,1,2,3,6,5,7])) (DN (SW 1845 0 2 0 0 [0,4,1,2,3,6,5]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8264 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8284 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 8 0)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1942 0 2 0 0 [0,4,1,2,3,5,6,7])) (DG 7 0)) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl52_ok : checkNarSlice certNarTbl 9158 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8265 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8283 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1844 0 2 0 0 [0,4,1,2,3,7,6])) (DG 7 0)) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8266 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8263 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8282 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1940 0 2 0 0 [0,4,1,2,3,6,5,7]))) (DG 3 0))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl53_ok : checkNarSlice certNarTbl 9160 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8264 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8284 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1942 0 2 0 0 [0,4,1,2,3,5,6,7]))) (DG 3 0))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8263 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8281 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1941 0 2 0 0 [0,4,1,2,3,5,6,7]))) (DG 3 0))) (DL 0))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8265 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8283 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1844 0 2 0 0 [0,4,1,2,3,7,6]))) (DG 3 0))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8266 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl54_ok : checkNarSlice certNarTbl 9164 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8266 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8265 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8264 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8267 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8285 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl55_ok : checkNarSlice certNarTbl 9168 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8285 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8266 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DG 8 0)) (DL 5)) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8263 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8264 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8265 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8266 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl56_ok : checkNarSlice certNarTbl 9174 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8285 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8266 2 0 1 0 [5,8,6,7,0,1,2,3,4])) (DG 8 0)) (DL 5))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8266 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 6) (DN (SW 8354 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl57_ok : checkNarSlice certNarTbl 9180 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,7,8,3,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8342 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DG 5 1)) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1256 2 0 0 0 [4,4,7,6,3,2])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 8) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8343 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 5 1)) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 1256 2 0 0 0 [4,4,6,5,3,2])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 7) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8342 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 1) (SB (SW 1389 0 2 0 0 [0,3,1,2,4,6])) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0)))) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8343 0 2 1 0 [0,2,1,6,8,7,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 1) (SB (SW 1389 0 2 0 0 [0,3,1,2,4,5])) (DF 1) (DF 1) (DF 4) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl58_ok : checkNarSlice certNarTbl 9185 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1256 2 0 0 0 [4,4,6,5,3,2])) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 8 0) (DN (SW 8354 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8263 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8281 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1941 1 0 0 0 [3,7,5,6,4,0,1,2])) (DG 5 0)) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8264 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DG 8 0)) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl59_ok : checkNarSlice certNarTbl 9189 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8335 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6])) (DG 7 0)) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8263 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8264 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
]
private theorem sl60_ok : checkNarSlice certNarTbl 9193 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,6,7,4,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8335 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8263 1 2 0 0 [2,4,5,3,6,8,7,0,1])) (DN (SW 8282 1 0 2 0 [2,4,3,5,0,1,6,8,7]))) (DG 5 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1940 1 0 0 0 [2,7,4,5,3,0,6,1])) (DG 4 0)) (DG 1 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl61_ok : checkNarSlice certNarTbl 9197 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8265 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8265 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 2 0 0 [3,5,8])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 410 1 2 0 0 [3,5,6])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 2 0 0 [3,5,8])) (DG 5 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 407 2 0 0 0 [6,7,0])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 7 0) (DN (SW 8412 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 2 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DN (SW 1933 1 0 0 0 [3,7,5,4,6,0,2,1]))) (DG 2 0))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 105 0 0 0 0 [0,3,2]))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 1 0 0 0 [1,0,2])))
]
private theorem sl62_ok : checkNarSlice certNarTbl 9201 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,8,7,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1]))) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (SB (SW 1743 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1520 2 1 0 0 [5,1,6,0,3,2]))) (DL 1))))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1744 1 0 0 0 [7,7,5,3,6,1,2]))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3560 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8402 2 0 1 0 [6,7,8,0,2,1,5,3,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8408 2 0 1 0 [6,7,8,0,2,1,5,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1570 2 1 0 0 [1,6,7,0,4,2])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1520 2 1 0 0 [5,1,6,0,3,2]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,3,5])))
]
private theorem sl63_ok : checkNarSlice certNarTbl 9205 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 1 2 0 [0,1,2,4,5,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 407 2 1 0 0 [6,8,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 407 2 0 0 0 [6,7,0])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 407 2 0 0 0 [6,7,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3582 0 1 2 0 [0,1,2,3,5,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 408 2 1 0 0 [6,8,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 407 2 0 0 0 [6,7,0])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 407 2 0 0 0 [6,7,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 1 2 0 0 [5,4,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1520 1 2 0 0 [2,0,3,1,7,5]))) (DL 1))) (DL 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 2 0 0 0 [4,6,5,3,2,1]))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl64_ok : checkNarSlice certNarTbl 9207 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3378 1 0 2 0 [3,5,1,2,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 407 2 0 0 0 [6,7,0])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 5825 0 2 1 0 [0,1,3,2,6,7,8,5]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,7,4,5]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 207 0 0 0 0 [0,6,1,3])) (DN (SW 207 0 0 0 0 [0,6,1,3]))))) (DL 0))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl65_ok : checkNarSlice certNarTbl 9210 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,7,4,5]))))) (DL 0))))) (DF 5) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5]))))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,6,1,3]))))) (DL 0))))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5]))))) (DL 0))))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl66_ok : checkNarSlice certNarTbl 9212 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (SB (SW 1718 0 2 0 0 [0,0,1,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1719 0 2 0 0 [0,0,1,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl67_ok : checkNarSlice certNarTbl 9215 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0))) (DL 0))))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1718 0 1 0 0 [0,0,1,2,7,4,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2])) (DN (SW 1106 0 2 0 0 [0,1,2,4,3]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl68_ok : checkNarSlice certNarTbl 9217 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2]))) (DL 3))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1719 0 2 0 0 [0,0,1,3,5,6,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 9219 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DN (SW 8408 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 1729 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 7) (BP 1 (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5]))))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,4,1,7,6]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8385 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8406 0 2 1 0 [0,2,1,5,6,8,7,4,3]))) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [0,2,3,1,6,7])) (DG 5 0)) (DL 1)) (BS 2 (BP 2 (DN (SW 1526 2 1 0 0 [1,7,6,0,3,2])) (DG 5 0)) (DL 1))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 6) (BP 1 (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4])) (DN (SW 179 1 0 0 0 [6,3,4]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)))) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3))
]
private theorem sl70_ok : checkNarSlice certNarTbl 9222 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1729 1 0 0 0 [7,7,5,3,6,1,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1729 1 2 0 0 [0,0,2,4,1,7,6]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8378 2 0 1 0 [5,8,6,7,0,2,1,4,3])) (DN (SW 8405 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (DG 2 0)) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1525 1 2 0 0 [0,2,3,1,6,7])) (DG 5 0)) (DL 1))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 6) (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,5,2,6,3,4]))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 0 2 0 [3,5,1,2,8,7]))) (DG 2 0))))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1743 1 0 0 0 [7,7,5,3,6,1,2]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1743 1 2 0 0 [0,0,2,4,1,7,6]))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4))
]
private theorem sl71_ok : checkNarSlice certNarTbl 9224 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8])) (DN (SW 8385 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8405 0 2 1 0 [0,2,1,8,7,3,4,6,5])) (DN (SW 8406 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 207 1 0 0 0 [3,7,5,6])) (DN (SW 53 1 0 0 0 [3,6]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1520 0 2 0 0 [0,3,1,4,6,5])) (DN (SW 179 2 0 0 0 [4,6,5]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1577 1 2 0 0 [0,4,5,1,6,7]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8378 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8405 0 2 1 0 [0,2,1,8,7,3,4,6,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1520 0 2 0 0 [0,3,1,4,6,5]))) (DG 2 0))) (DL 0))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1718 2 1 0 0 [1,1,7,6,0,5,4])))
]
private theorem sl72_ok : checkNarSlice certNarTbl 9227 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 2 1 0 [2,1,7,8,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7]))) (DG 2 0))) (DL 0))))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1570 0 1 0 0 [6,2,1,7,3,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 1 0 0 [1,6,7,0,4,2]))),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [1,2,3,5,7,8])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 408 2 1 0 0 [6,8,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 0 1 0 0 [1,4])) (DG 6 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 461 2 0 0 0 [8,7,1])) (DG 6 1)) (DG 3 0))) (BP 1 (DG 5 0) (DG 5 0))) (DR 0)) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 12 0 0 0 0 [0,4])) (DF 2) (DF 5) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 461 1 0 0 0 [5,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [8,7,1]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl73_ok : checkNarSlice certNarTbl 9229 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 461 1 0 0 0 [5,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 461 2 0 0 0 [8,6,1]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3378 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 408 0 2 0 0 [0,2,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 408 0 1 0 0 [0,1,4])) (DN (SW 408 0 1 0 0 [0,1,4]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3378 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 408 0 1 0 0 [0,1,4]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [4,5,1])) (DN (SW 392 0 2 0 0 [0,3,8]))) (DG 7 1)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,6])) (DN (SW 392 0 1 0 0 [0,2,6]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4)) (DR 0)) (DL 0))) (DF 8) (DF 8) (DF 3) (DF 3) (DF 8) (DF 8) (DF 8) (DF 3)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [2,0,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl74_ok : checkNarSlice certNarTbl 9233 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [3,4,1])) (DN (SW 426 1 0 0 0 [3,4,1]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,5])) (DN (SW 392 0 1 0 0 [0,2,5]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 8) (DF 8) (DF 7) (DF 7) (DF 8) (DF 8) (DF 8) (DF 7)) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [3,4,1])) (DG 6 1)) (DG 6 0)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,5])) (DG 6 1)) (BP 2 (DG 8 0) (DG 6 1)))) (DL 3)) (DR 0)) (DL 0))) (DF 7) (DF 8) (DF 7) (DF 6) (DF 8) (DF 6) (DF 8) (DF 7)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [3,4,1])) (DN (SW 426 1 0 0 0 [3,4,1]))) (DG 7 1)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,5])) (DN (SW 392 0 1 0 0 [0,2,5]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 8) (DF 8) (DF 6) (DF 6) (DF 8) (DF 8) (DF 8) (DF 6)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [1,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 9237 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [3,4,1])) (DG 6 0)) (DG 7 1)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,5])) (DG 6 0)) (BP 2 (DG 8 0) (DG 6 0)))) (DL 3)) (DR 0)) (DL 0))) (DF 6) (DF 8) (DF 6) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 766 1 2 0 0 [3,4,6,7])) (DN (SW 392 0 2 0 0 [0,2,8]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,1,4])) (DN (SW 392 0 1 0 0 [0,1,4]))) (DL 6))) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 2) (DF 2) (DF 6) (DF 6) (DF 6) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 9240 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8150 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,6]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8))
]
private theorem sl77_ok : checkNarSlice certNarTbl 9242 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8149 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,6,8,7,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 172 0 0 0 0 [0,4,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 51 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 2 1 0 0 [1,6,4,5,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8))
]
private theorem sl78_ok : checkNarSlice certNarTbl 9243 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8263 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8281 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8282 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 8304 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1941 0 1 0 0 [0,7,1,3,2,4,5,6])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (DG 1 0)) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1940 0 2 0 0 [0,4,1,2,3,6,5,7])) (DN (SW 1845 0 2 0 0 [0,4,1,2,3,6,5]))) (DG 3 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8264 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8284 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1942 0 2 0 0 [0,4,1,2,3,5,6,7])) (DG 7 0)) (DG 3 0)) (DG 1 0)) (DL 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl79_ok : checkNarSlice certNarTbl 9244 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8265 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8283 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DG 8 0)) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1844 0 2 0 0 [0,4,1,2,3,7,6])) (DG 7 0)) (DG 3 0)) (DG 1 0)) (DL 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8266 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8264 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8284 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1942 0 2 0 0 [0,4,1,2,3,5,6,7]))) (DG 3 0)) (DG 1 0)) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl80_ok : checkNarSlice certNarTbl 9246 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8265 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8283 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1844 0 2 0 0 [0,4,1,2,3,7,6]))) (DG 3 0)) (DG 1 0)) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8267 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (DG 5 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8285 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 5 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8267 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 9250 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3380 0 2 1 0 [2,1,6,7,3,5])) (DG 5 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8343 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DG 5 1)) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (SB (SW 1131 0 2 0 0 [3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3380 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8343 0 2 1 0 [0,2,1,6,8,7,3,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (SB (SW 1256 0 2 0 0 [0,3,1,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8624 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 6 0))) (DL 4)) (DR 0)) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8625 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (SB (SW 2 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 9255 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8385 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 5825 0 2 1 0 [0,1,3,2,6,7,8,5]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8406 2 0 1 0 [6,7,8,0,3,1,2,4,5])) (DN (SW 4414 0 2 1 0 [0,1,3,2,6,7,5]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 5 0) (DG 5 0)) (BP 1 (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])) (DN (SW 1526 0 1 0 0 [0,1,2,7,4,5])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 207 0 0 0 0 [0,6,1,3])) (DN (SW 207 0 0 0 0 [0,6,1,3])))) (BS 1 (DG 2 0) (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1520 2 1 0 0 [4,1,5,0,3,2])) (DN (SW 53 2 0 0 0 [4,5]))) (DL 1)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DN (SW 53 2 0 0 0 [4,5]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2))
]
private theorem sl83_ok : checkNarSlice certNarTbl 9259 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8378 0 2 1 0 [0,1,3,2,6,7,8,4,5])) (DN (SW 8390 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 8405 2 1 0 0 [6,8,7,5,4,0,3,2,1])) (DN (SW 4412 0 1 2 0 [0,1,2,3,5,6,7]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 5 0)) (BP 1 (DG 2 1) (DN (SW 1525 0 1 0 0 [0,1,2,7,4,5])))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DG 2 1) (DN (SW 207 0 0 0 0 [0,6,1,3])))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DN (SW 53 0 0 0 0 [0,3]))))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1520 2 1 0 0 [4,1,5,0,3,2])) (DN (SW 53 2 0 0 0 [4,5]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2))
]
private theorem sl84_ok : checkNarSlice certNarTbl 9260 sl84 = true := rfl

private def st_9261 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 5),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7)]
private def t4 : NarTree := (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8377 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8384 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8386 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 8393 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8400 1 2 0 0 [4,6,5,7,8,0,2,3,1])) (DN (SW 5828 1 0 2 0 [4,5,0,2,1,3,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 5828 2 0 1 0 [7,8,0,3,1,2,4,5])) (DN (SW 8417 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1846 0 1 0 0 [7,1,3,2,4,5,6])) (DG 6 0)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))) (DL 0)))))
private theorem t4_ok : checkNarTree certNarTbl st_9261 3 t4 = true := rfl
private def t3 : NarTree := FR 1 t4 (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1506 0 2 0 0 [4,1,2,3,5,7])) (DN (SW 1849 2 0 0 0 [5,7,0,4,3,1,2]))) (DG 3 0)) (DG 2 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DN (SW 207 0 0 0 0 [0,5,1,3])) (DG 2 0)) (DL 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))
private theorem t3_ok : checkNarTree certNarTbl st_9261 1 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private def t2 : NarTree := FR 0 t3 (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1853 1 2 0 0 [2,0,3,4,5,1,6])) (DN (SW 53 2 0 0 0 [5,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 53 1 0 0 0 [2,3])) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t2_ok : checkNarTree certNarTbl st_9261 0 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private theorem st_9261_ok : ∃ st tr, certNarTbl.get 9261 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9261) (tr := t2) rfl (checkNarRoot_of rfl t2_ok)

private def st_9262 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t6 : NarTree := (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8380 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DN (SW 8383 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8382 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DN (SW 8395 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5824 2 1 0 0 [6,8,7,4,5,0,3,2])) (DN (SW 8399 1 0 2 0 [4,5,0,2,1,3,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8398 2 1 0 0 [6,8,7,4,5,0,3,2,1])) (DN (SW 8418 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1854 0 2 0 0 [0,1,2,3,4,6,5])) (DN (SW 53 2 0 0 0 [4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1519 1 0 0 0 [4,6,5,0,1,3])) (DN (SW 1106 0 1 0 0 [0,1,3,4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6))))
private theorem t6_ok : checkNarTree certNarTbl st_9262 1 t6 = true := rfl
private def t5 : NarTree := FR 0 t6 (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1850 2 1 0 0 [4,1,6,5,2,0,3])) (DN (SW 1852 1 2 0 0 [2,0,3,4,1,5,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 1851 2 1 0 0 [4,1,6,5,2,0,3])) (DN (SW 1855 2 1 0 0 [4,1,6,5,2,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))
private theorem t5_ok : checkNarTree certNarTbl st_9262 0 t5 = true := checkNarTree_freeze_fast_of rfl t6_ok rfl
private theorem st_9262_ok : ∃ st tr, certNarTbl.get 9262 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9262) (tr := t5) rfl (checkNarRoot_of rfl t5_ok)

private def st_9263 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t8 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8385 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6])) (DN (SW 5825 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1])) (DN (SW 8406 1 0 2 0 [4,5,6,0,2,1,3,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 53 1 0 0 0 [4,6]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (SB (SW 1577 0 2 0 0 [0,1,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5))))
private theorem t8_ok : checkNarTree certNarTbl st_9263 1 t8 = true := rfl
private def t7 : NarTree := FR 0 t8 (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1520 1 2 0 0 [2,0,3,1,6,5])) (DN (SW 179 2 0 0 0 [1,6,5]))) (DL 1)) (BS 2 (BP 2 (DN (SW 53 1 0 0 0 [2,3])) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t7_ok : checkNarTree certNarTbl st_9263 0 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private theorem st_9263_ok : ∃ st tr, certNarTbl.get 9263 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9263) (tr := t7) rfl (checkNarRoot_of rfl t7_ok)

private def st_9264 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t10 : NarTree := (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8379 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8387 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8388 0 2 1 0 [0,1,3,2,6,8,7,4,5])) (DN (SW 8394 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8410 1 0 2 0 [4,5,0,2,1,3,7,6,8])) (DN (SW 8411 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4414 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1687 0 2 0 0 [0,4,1,2,3,7,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 207 0 0 0 0 [0,6,1,3])) (DN (SW 207 0 0 0 0 [0,6,1,3]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7))))
private theorem t10_ok : checkNarTree certNarTbl st_9264 1 t10 = true := rfl
private def t9 : NarTree := FR 0 t10 (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1520 1 2 0 0 [2,0,3,1,6,4])) (DN (SW 179 2 0 0 0 [1,6,4]))) (DL 1)) (BS 2 (BP 2 (DN (SW 53 1 0 0 0 [2,3])) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))
private theorem t9_ok : checkNarTree certNarTbl st_9264 0 t9 = true := checkNarTree_freeze_fast_of rfl t10_ok rfl
private theorem st_9264_ok : ∃ st tr, certNarTbl.get 9264 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9264) (tr := t9) rfl (checkNarRoot_of rfl t9_ok)

private def st_9265 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t12 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8389 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8391 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 8396 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8])) (DN (SW 4413 0 1 2 0 [0,1,2,3,5,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 4413 0 2 1 0 [0,1,3,2,8,4,5])) (DN (SW 4415 0 1 2 0 [0,1,2,3,4,5,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 207 0 0 0 0 [0,7,1,3])) (DN (SW 207 0 0 0 0 [0,7,1,3]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,3])) (DN (SW 53 0 0 0 0 [0,3]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 207 0 0 0 0 [0,4,1,2])) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5))))
private theorem t12_ok : checkNarTree certNarTbl st_9265 1 t12 = true := rfl
private def t11 : NarTree := FR 0 t12 (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1545 1 2 0 0 [0,3,2,4,1,6])) (DN (SW 179 2 0 0 0 [1,6,5]))) (DL 1)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t11_ok : checkNarTree certNarTbl st_9265 0 t11 = true := checkNarTree_freeze_fast_of rfl t12_ok rfl
private theorem st_9265_ok : ∃ st tr, certNarTbl.get 9265 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9265) (tr := t11) rfl (checkNarRoot_of rfl t11_ok)

private def sl85 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8378 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8390 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8405 1 2 0 0 [4,6,5,8,7,0,2,3,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1718 2 0 0 0 [5,5,7,6,0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 207 0 0 0 0 [0,4,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1520 1 2 0 0 [2,0,3,1,6,5]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8))
]
private theorem sl85_ok : checkNarSlice certNarTbl 9266 sl85 = true := rfl

private def st_9267 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,0] [[0,1,0,1]] [] [] 7 7),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t14 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 5823 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 5823 2 0 1 0 [6,8,7,0,1,2,3,5])) (DN (SW 8397 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5823 1 2 0 0 [3,4,5,6,8,7,0,2])) (DN (SW 8397 1 2 0 0 [3,4,5,6,8,7,0,2,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 8397 2 0 1 0 [6,8,7,0,1,2,3,5,4])) (DN (SW 5834 0 1 2 0 [0,1,2,3,4,5,6,7]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1519 0 1 0 0 [0,6,1,3,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0)) (BS 1 (BP 1 (DN (SW 1106 1 0 0 0 [3,4,5,0,6])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1519 2 0 0 0 [4,3,6,0,1,2])) (DN (SW 1106 0 2 0 0 [0,1,2,4,3]))) (DL 3)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))))
private theorem t14_ok : checkNarTree certNarTbl st_9267 1 t14 = true := rfl
private def t13 : NarTree := FR 0 t14 (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1519 1 2 0 0 [1,0,2,4,6,5])) (DN (SW 53 2 0 0 0 [4,5]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1106 2 1 0 0 [4,6,5,1,0])) (DN (SW 53 2 0 0 0 [4,5]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t13_ok : checkNarTree certNarTbl st_9267 0 t13 = true := checkNarTree_freeze_fast_of rfl t14_ok rfl
private theorem st_9267_ok : ∃ st tr, certNarTbl.get 9267 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9267) (tr := t13) rfl (checkNarRoot_of rfl t13_ok)

private def sl86 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8402 0 2 1 0 [0,2,1,6,7,8,3,5,4])) (DN (SW 8408 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8420 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8408 2 0 1 0 [6,7,8,0,2,1,5,3,4])) (DN (SW 8427 0 2 1 0 [0,2,1,6,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 1594 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1594 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 1520 2 1 0 0 [5,1,6,0,3,2])) (DN (SW 53 2 0 0 0 [5,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DN (SW 53 2 0 0 0 [5,6]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 9268 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 1 0 2 0 [3,5,1,2,8,7])) (DN (SW 8403 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8403 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DN (SW 8420 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (SB (SW 1744 1 0 0 0 [7,7,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 53 0 0 0 0 [0,2]))))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1744 1 2 0 0 [0,0,2,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1520 2 1 0 0 [5,1,6,0,3,2])) (DN (SW 53 2 0 0 0 [5,6]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 9269 sl87 = true := rfl

private def st_9270 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 5),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,1] [[0,1,0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t16 : NarTree := (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,3,5,6,7])) (DN (SW 8404 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8404 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DN (SW 8409 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8419 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8421 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8421 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DN (SW 8425 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1577 1 2 0 0 [0,3,4,1,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7])) (DN (SW 179 2 0 0 0 [1,7,5]))) (DL 1)) (BS 2 (BP 2 (DN (SW 179 1 0 0 0 [0,3,2])) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1520 0 1 0 0 [0,6,2,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))))
private theorem t16_ok : checkNarTree certNarTbl st_9270 2 t16 = true := rfl
private def t15 : NarTree := FR 1 t16 (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1520 0 2 0 0 [0,3,1,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))
private theorem t15_ok : checkNarTree certNarTbl st_9270 0 t15 = true := checkNarTree_freeze_fast_of rfl t16_ok rfl
private theorem st_9270_ok : ∃ st tr, certNarTbl.get 9270 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9270) (tr := t15) rfl (checkNarRoot_of rfl t15_ok)

private def st_9271 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2] [] [0,1] [0] 6 2),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7)]
private def t18 : NarTree := (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,7,8])) (DN (SW 8401 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8401 0 2 1 0 [0,2,1,6,7,8,3,4,5])) (DN (SW 8407 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8401 1 2 0 0 [3,5,4,6,8,7,0,1,2])) (DN (SW 8407 1 0 2 0 [3,4,5,0,1,2,6,8,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8407 2 0 1 0 [6,7,8,0,2,1,3,5,4])) (DN (SW 8426 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 1574 0 1 0 0 [6,2,1,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,6,7])) (DN (SW 53 2 0 0 0 [5,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))))
private theorem t18_ok : checkNarTree certNarTbl st_9271 1 t18 = true := rfl
private def t17 : NarTree := FR 0 t18 (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6])) (DN (SW 53 2 0 0 0 [5,6]))) (DL 1)) (BS 2 (BP 2 (DN (SW 53 1 0 0 0 [2,3])) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t17_ok : checkNarTree certNarTbl st_9271 0 t17 = true := checkNarTree_freeze_fast_of rfl t18_ok rfl
private theorem st_9271_ok : ∃ st tr, certNarTbl.get 9271 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9271) (tr := t17) rfl (checkNarRoot_of rfl t17_ok)

private def st_9272 : NState := [(NF [0] [] [0,1] [0] 6 2),(NF [0,1,0] [[0,1],[0,1]] [] [] 7 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 7 7),(NF [1] [] [0,1] [0] 6 2),(NF [1,0,1] [[0,1],[0,1]] [] [] 7 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 7 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 7 7),(NF [2,2] [[0,1,0,1]] [] [] 7 7)]
private def t20 : NarTree := (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DN (SW 8402 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8403 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8408 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DN (SW 8408 1 0 2 0 [3,4,5,0,1,2,7,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8420 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 8427 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1574 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1520 0 2 0 0 [0,3,1,4,7,6])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1574 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1520 1 2 0 0 [2,0,3,1,7,5])) (DN (SW 179 2 0 0 0 [1,7,5]))) (DL 1)) (BS 2 (BP 2 (DN (SW 53 1 0 0 0 [2,3])) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
private theorem t20_ok : checkNarTree certNarTbl st_9272 4 t20 = true := rfl
private def t19 : NarTree := FR 2 t20 (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1551 0 1 0 0 [6,2,1,7,4,5])) (DN (SW 53 1 0 0 0 [3,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 53 0 0 0 0 [0,2])) (DN (SW 53 0 0 0 0 [0,2]))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)))
private theorem t19_ok : checkNarTree certNarTbl st_9272 0 t19 = true := checkNarTree_freeze_fast_of rfl t20_ok rfl
private theorem st_9272_ok : ∃ st tr, certNarTbl.get 9272 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_9272) (tr := t19) rfl (checkNarRoot_of rfl t19_ok)

private def sl88 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8403 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8420 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (SB (SW 1570 2 0 0 0 [4,6,5,3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1520 0 2 0 0 [0,3,1,4,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (SB (SW 1570 2 1 0 0 [1,5,6,0,4,3])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1520 1 2 0 0 [2,0,3,1,7,5]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl88_ok : checkNarSlice certNarTbl 9273 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 6469 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DN (SW 9098 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 1514 2 0 0 0 [4,6,5,3,2,1])) (DG 6 0)) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (DN (SW 1514 2 1 0 0 [1,5,6,0,4,3])) (DG 5 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 5 0) (DN (SW 1595 0 1 0 0 [6,6,2,1,7,4,5]))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))))
]
private theorem sl89_ok : checkNarSlice certNarTbl 9274 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 766 0 1 0 0 [0,1,4,5])) (DN (SW 426 0 2 0 0 [0,3,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 426 0 1 0 0 [0,2,6])) (DN (SW 426 0 1 0 0 [0,2,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [4,5,1])) (DN (SW 392 0 2 0 0 [0,3,8]))) (DG 7 1)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,6])) (DN (SW 392 0 1 0 0 [0,2,6]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 99 1 0 0 0 [4,7,6]))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 99 0 0 0 0 [0,4,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [2,0,4])))
]
private theorem sl90_ok : checkNarSlice certNarTbl 9275 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 766 0 1 0 0 [0,1,4,5])) (DN (SW 426 0 2 0 0 [0,3,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 742 1 0 0 0 [4,5,0,2])) (DN (SW 392 1 2 0 0 [4,6,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [4,5,1])) (DN (SW 392 0 2 0 0 [0,3,8]))) (DG 6 0)) (BS 2 (BP 2 (DN (SW 392 1 0 0 0 [4,5,1])) (DN (SW 392 0 2 0 0 [0,3,8]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 4))) (DL 0))) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 99 0 0 0 0 [0,7,1]))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 99 0 0 0 0 [0,4,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 80 1 0 0 0 [0,2,3])))
]
private theorem sl91_ok : checkNarSlice certNarTbl 9276 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 766 0 1 0 0 [0,1,3,4])) (DN (SW 766 0 1 0 0 [0,1,3,4]))) (DL 6)) (BS 2 (BP 2 (DN (SW 426 0 1 0 0 [0,2,5])) (DN (SW 392 2 1 0 0 [6,8,5]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [3,4,1])) (DN (SW 392 2 0 0 0 [6,7,1]))) (DL 6)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,5])) (DN (SW 392 0 1 0 0 [0,2,5]))) (DL 6))) (DL 3))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 99 0 0 0 0 [0,6,1]))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 99 0 0 0 0 [0,3,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [1,0,3])))
]
private theorem sl92_ok : checkNarSlice certNarTbl 9277 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 766 0 1 0 0 [0,1,3,4])) (DN (SW 766 0 1 0 0 [0,1,3,4]))) (DG 6 1)) (BS 2 (BP 2 (DN (SW 426 0 1 0 0 [0,2,5])) (DN (SW 426 0 1 0 0 [0,2,5]))) (DG 6 1))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [3,4,1])) (DN (SW 426 1 0 0 0 [3,4,1]))) (DG 7 1)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,5])) (DN (SW 392 0 1 0 0 [0,2,5]))) (BP 2 (DG 8 0) (DG 8 0)))) (DL 3))) (DL 0))) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (DF 8) (SB (SW 99 0 0 0 0 [0,6,1]))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 99 0 0 0 0 [0,3,1]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [1,0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 766 0 1 0 0 [0,1,3,4])) (DG 6 0)) (DG 6 1)) (BS 2 (BP 2 (DN (SW 426 0 1 0 0 [0,2,5])) (DG 6 0)) (DG 6 1))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 1 0 0 0 [3,4,1])) (DG 6 0)) (DG 7 1)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,5])) (DG 6 0)) (BP 2 (DG 8 0) (DG 6 0)))) (DL 3))) (DL 0))) (DF 8) (DF 8) (SB (SW 99 0 0 0 0 [0,6,1])) (DF 6) (DF 8) (DF 6) (DF 8) (DF 8)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl93_ok : checkNarSlice certNarTbl 9278 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 766 0 2 0 0 [0,1,6,7])) (DN (SW 426 1 2 0 0 [3,5,8]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 426 0 1 0 0 [0,2,4])) (DN (SW 392 1 2 0 0 [3,5,8]))) (DL 6))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 426 2 0 0 0 [6,7,1])) (DN (SW 392 2 0 0 0 [6,7,1]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 392 0 1 0 0 [0,2,4])) (DN (SW 392 0 1 0 0 [0,2,4]))) (DL 6))) (DL 3))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 99 0 0 0 0 [0,6,1]))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 99 2 0 0 0 [4,3,6]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 99 1 0 0 0 [1,0,2]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9096 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,2,4,1,6,5])) (DG 7 0)) (DL 1)) (DG 3 0)) (DL 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl94_ok : checkNarSlice certNarTbl 9280 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9096 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 4 0)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1551 1 2 0 0 [0,2,4,1,6,5]))) (DL 1)) (DG 3 0)) (DL 0))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8335 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8335 1 2 0 0 [3,5,4,7,8,6,0,1,2])) (DG 8 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9097 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 8 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6])) (DG 7 0)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 53 0 0 0 0 [0,1])) (DG 7 0)) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [0,3,4,1,6,5])) (DG 7 0)) (DL 1)) (BS 2 (BP 2 (DN (SW 53 1 0 0 0 [2,3])) (DG 7 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl95_ok : checkNarSlice certNarTbl 9282 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3560 0 1 2 0 [0,1,2,4,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8335 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8335 1 2 0 0 [3,5,4,7,8,6,0,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 9097 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1551 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1551 1 2 0 0 [0,3,4,1,6,5]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9096 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1551 1 2 0 0 [0,2,4,1,6,5]))) (DL 1))) (DL 0))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl96_ok : checkNarSlice certNarTbl 9284 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7719 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8386 0 2 1 0 [0,1,3,2,7,8,4,5,6]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8400 1 2 0 0 [4,6,5,7,8,0,2,3,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5828 2 0 1 0 [7,8,0,3,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))
]
private theorem sl97_ok : checkNarSlice certNarTbl 9286 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7719 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8384 0 2 1 0 [0,1,3,2,6,7,8,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8400 2 1 0 0 [6,8,7,4,5,0,3,2,1]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 5828 2 0 1 0 [6,7,0,3,1,2,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl98_ok : checkNarSlice certNarTbl 9287 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7722 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8383 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5824 1 2 0 0 [4,5,6,7,8,0,2,3]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8399 2 0 1 0 [7,8,0,3,1,2,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1519 2 0 0 0 [5,4,6,0,1,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1850 1 2 0 0 [2,0,3,4,5,1,6]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1852 2 1 0 0 [5,1,6,2,0,4,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))
]
private theorem sl99_ok : checkNarSlice certNarTbl 9288 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7721 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8388 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8410 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4412 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 53 1 0 0 0 [2,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8))
]
private theorem sl100_ok : checkNarSlice certNarTbl 9289 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7722 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8382 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5824 2 1 0 0 [6,8,7,4,5,0,3,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8398 2 1 0 0 [6,8,7,4,5,0,3,2,1]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 1854 0 2 0 0 [0,1,2,3,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1850 2 1 0 0 [4,1,6,5,2,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 1851 2 1 0 0 [4,1,6,5,2,0,3]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6))
]
private theorem sl101_ok : checkNarSlice certNarTbl 9290 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7721 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8387 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8410 2 0 1 0 [7,8,0,3,1,2,6,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8411 2 0 1 0 [7,8,0,3,1,2,6,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 201 2 0 0 0 [5,5,1,6]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7))
]
private theorem sl102_ok : checkNarSlice certNarTbl 9291 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8391 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,6]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8))
]
private theorem sl103_ok : checkNarSlice certNarTbl 9292 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8389 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 2 1 0 [0,1,3,2,6,8,7,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 4413 0 2 1 0 [0,1,3,2,8,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 53 0 0 0 0 [0,2]))) (DG 3 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 2 1 0 0 [1,6,4,5,0,3]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8))
]
private theorem sl104_ok : checkNarSlice certNarTbl 9293 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 7722 2 0 1 0 [5,8,6,7,0,1,2,3,4]))) (DL 5)) (BS 2 (BP 2 (DR 5) (DN (SW 8382 2 0 1 0 [5,8,6,7,0,1,2,3,4]))) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 8383 2 1 0 0 [5,8,7,6,3,4,0,2,1]))) (DL 5)) (BS 2 (BP 2 (DR 5) (DN (SW 8395 2 0 1 0 [5,8,6,7,0,1,2,3,4]))) (DL 5))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 1854 2 0 0 0 [3,6,5,4,0,1,2]))) (DL 3)) (BS 2 (BP 2 (DR 3) (DN (SW 53 0 0 0 0 [0,2]))) (DL 3))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 1519 1 2 0 0 [1,0,2,3,6,4]))) (DL 3)) (BS 2 (BP 2 (DR 3) (DN (SW 1106 2 1 0 0 [3,6,4,1,0]))) (DL 3))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7719 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8400 1 2 0 0 [4,6,5,7,8,0,2,3,1]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl105_ok : checkNarSlice certNarTbl 9294 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7721 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8410 1 0 2 0 [4,5,0,2,1,3,7,6,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1))) (DL 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 7722 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5824 1 2 0 0 [4,5,6,7,8,0,2,3]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1850 1 2 0 0 [2,0,3,4,5,1,6]))) (DL 1))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 5832 0 1 2 0 [0,1,2,3,4,5,6,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,6]))) (DL 1))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5))
]
private theorem sl106_ok : checkNarSlice certNarTbl 9296 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 7722 2 0 1 0 [5,8,6,7,0,1,2,3,4]))) (DL 5))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DR 5) (DN (SW 8383 2 1 0 0 [5,8,7,6,3,4,0,2,1]))) (DL 5))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 3) (DN (SW 1519 1 2 0 0 [1,0,2,3,6,4]))) (DL 3))) (DL 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 7722 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DL 2)) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 1) (DN (SW 8382 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1854 1 2 0 0 [0,2,1,3,4,6,5]))) (DG 3 0))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl107_ok : checkNarSlice certNarTbl 9299 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8404 0 2 1 0 [0,2,1,6,8,7,3,5,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8419 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8421 0 2 1 0 [0,2,1,6,8,7,3,5,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 179 1 0 0 0 [0,3,2]))) (DL 1))) (DL 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 201 0 0 0 0 [0,0,3,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))
]
private theorem sl108_ok : checkNarSlice certNarTbl 9301 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 7719 2 0 1 0 [5,8,6,7,0,2,1,3,4]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8384 2 0 1 0 [5,8,6,7,0,2,1,3,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 8386 2 1 0 0 [5,8,7,6,3,4,0,2,1]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8393 2 0 1 0 [5,8,6,7,0,2,1,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 201 2 0 0 0 [4,4,3,6]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 53 0 0 0 0 [0,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 201 2 0 0 0 [4,4,1,5]))) (DL 1)) (BS 2 (BP 2 (DR 1) (DN (SW 201 2 0 0 0 [4,4,1,5]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8419 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7]))) (DL 1))) (DL 0))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))
]
private theorem sl109_ok : checkNarSlice certNarTbl 9302 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 7719 1 0 2 0 [3,5,4,6,0,1,2,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 8386 1 2 0 0 [3,5,6,4,7,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 201 1 0 0 0 [2,2,0,3]))) (DL 1))) (DL 0))))) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 7721 1 0 2 0 [2,4,3,5,0,1,7,6,8])) (DN (SW 8387 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 8388 1 2 0 0 [2,4,5,3,7,8,6,0,1])) (DN (SW 8394 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 201 1 0 0 0 [1,1,0,2])) (DN (SW 201 1 0 0 0 [1,1,0,2]))) (DG 4 0))) (DL 0))))) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 201 1 0 0 0 [2,2,7,5]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 201 1 0 0 0 [2,2,7,5]))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl110_ok : checkNarSlice certNarTbl 9304 sl110 = true := rfl

private def sl111 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7719 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8384 1 2 0 0 [2,4,5,3,6,8,7,0,1]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 201 1 0 0 0 [1,1,0,2]))) (DG 4 0))) (DL 0))))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 7721 1 0 2 0 [2,4,3,5,0,1,7,6,8]))) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 8388 1 2 0 0 [2,4,5,3,7,8,6,0,1]))) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 4 1) (DN (SW 201 1 0 0 0 [1,1,0,2]))) (DG 4 0))) (DL 0))))) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 5971 0 2 1 0 [0,1,3,2,6,8,7,4])))) (BS 2 (DG 3 0) (DG 7 1))))) (DL 0))) (DF 2) (DF 7) (DF 2) (DF 2) (DF 5) (DF 2) (SB (SW 105 0 0 0 0 [4,0,1])) (DF 2)) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl111_ok : checkNarSlice certNarTbl 9306 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 8389 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DN (SW 8391 0 2 1 0 [0,1,3,2,7,8,4,6,5])) (DN (SW 8396 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 201 0 0 0 0 [0,0,7,3])) (DN (SW 201 0 0 0 0 [0,0,7,3]))) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 201 0 0 0 0 [0,0,4,2])) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 7721 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8387 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0))) (DL 0))))) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl112_ok : checkNarSlice certNarTbl 9309 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8391 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 8381 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 8389 0 2 1 0 [0,1,3,2,6,8,7,4,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 201 0 0 0 0 [0,0,4,2]))) (DG 3 0))) (DL 0))))) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl113_ok : checkNarSlice certNarTbl 9311 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 8404 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 8404 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DN (SW 8409 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DN (SW 201 0 0 0 0 [0,0,6,2])) (DN (SW 179 1 0 0 0 [7,4,5]))) (DG 1 0))) (DL 0))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 201 0 0 0 0 [0,0,3,1])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 8404 0 2 1 0 [0,2,1,6,8,7,3,5,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 201 0 0 0 0 [0,0,3,1]))) (DG 2 0))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9129 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1869 2 0 0 0 [6,5,7,4,3,1,2])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl114_ok : checkNarSlice certNarTbl 9313 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9130 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1688 0 2 0 0 [0,4,1,2,3,7,6])) (DG 3 1)) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9131 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9132 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9133 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9134 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl115_ok : checkNarSlice certNarTbl 9316 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9135 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9136 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 5)) (DL 5)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9138 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9139 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 9140 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DL 5)) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl116_ok : checkNarSlice certNarTbl 9321 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9141 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1952 0 2 0 0 [0,1,2,4,3,5,7,6])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1899 1 2 0 0 [0,0,3,4,1,6,7,5])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9142 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1898 1 2 0 0 [0,0,3,2,4,5,7,6])) (DG 4 1)) (DG 4 0))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9143 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1953 1 2 0 0 [2,0,4,3,5,6,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9144 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 1867 1 2 0 0 [1,0,3,2,4,7,5]))) (DG 4 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl117_ok : checkNarSlice certNarTbl 9326 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9145 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1954 1 2 0 0 [1,0,3,2,4,5,7,6])) (DG 4 1)) (DG 4 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9146 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1868 1 2 0 0 [1,0,3,2,4,7,5])) (DG 4 1)) (DG 4 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9147 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9148 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9149 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl118_ok : checkNarSlice certNarTbl 9330 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9150 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9151 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9152 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9153 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9154 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9155 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl119_ok : checkNarSlice certNarTbl 9335 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9203 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6761 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4905 0 2 1 0 [0,2,1,7,8,3,5,4]))) (DG 2 0))))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 873 0 2 0 0 [0,3,1,2,4]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1)) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 4909 0 2 1 0 [0,2,1,7,8,3,5,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1353 0 2 0 0 [3,1,2,4,6,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9208 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl120_ok : checkNarSlice certNarTbl 9341 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9210 0 2 1 0 [0,2,1,6,8,7,3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9206 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1570 2 1 0 0 [1,6,7,0,4,2])) (DR 1)) (DL 1))) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9209 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1571 1 2 0 0 [0,3,4,1,6,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6168 2 0 1 0 [6,8,7,0,1,2,3,4])) (DG 5 1)) (DL 6)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9215 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (SB (SW 1583 0 2 0 0 [0,1,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl121_ok : checkNarSlice certNarTbl 9346 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9216 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (SB (SW 1584 0 2 0 0 [0,1,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9217 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9217 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9218 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9219 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9220 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 9351 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9221 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9230 0 2 1 0 [0,2,1,6,8,7,3,4,5]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9227 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9228 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9229 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 6173 0 2 1 0 [0,1,3,6,8,7,4,5]))) (DG 7 1))) (DL 4)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 9357 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4560 0 1 2 0 [0,1,4,5,6,7,8])) (DG 3 1)) (DG 6 0))) (DL 4)) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 4557 0 2 1 0 [0,1,3,7,8,4,5])) (DG 3 1)) (DG 6 0))) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9232 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 6 0))) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)) (DL 0))) (DF 3) (DF 6) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9233 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 7 1))) (BP 1 (DG 2 1) (DG 5 0))) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 7) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9234 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9235 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl124_ok : checkNarSlice certNarTbl 9363 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9230 2 1 0 0 [6,8,7,5,4,3,0,2,1])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9261 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (DN (SW 1897 0 1 0 0 [0,7,1,3,2,4,5,6]))) (DG 2 0))) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1955 2 0 0 0 [6,5,7,0,4,3,1,2]))) (DG 3 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9264 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 1687 0 2 0 0 [0,4,1,2,3,7,6]))) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9262 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl125_ok : checkNarSlice certNarTbl 9369 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9265 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9242 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9243 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9267 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9263 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (SB (SW 1585 0 2 0 0 [0,1,3,5,6,7])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl126_ok : checkNarSlice certNarTbl 9373 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9266 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (SB (SW 1583 2 0 0 0 [5,7,6,0,3,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 5 1) (DN (SW 9267 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0))) (DG 2 0))) (DL 0))) (DF 6) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9272 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DN (SW 1574 0 2 0 0 [3,1,2,4,5,6]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1574 1 2 0 0 [0,3,4,1,6,5]))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9273 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DN (SW 1570 2 0 0 0 [4,6,5,3,2,1])) (DG 2 1)) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1570 2 1 0 0 [1,5,6,0,4,3])) (DR 1)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))
]
private theorem sl127_ok : checkNarSlice certNarTbl 9378 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9286 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9287 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9261 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9264 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9262 0 2 1 0 [0,1,3,2,7,8,4,6,5]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 7) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9265 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 9382 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9288 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9289 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9290 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9291 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9292 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9293 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl129_ok : checkNarSlice certNarTbl 9388 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9294 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 5)) (DL 5))) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9295 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9296 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9297 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9298 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9299 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DR 5)) (DL 5)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))
]
private theorem sl130_ok : checkNarSlice certNarTbl 9394 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9300 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DR 2)) (DL 2))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9301 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9270 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9302 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9303 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9304 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl131_ok : checkNarSlice certNarTbl 9400 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 1) (DN (SW 9305 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9306 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9307 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 8) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 9309 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 8) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9310 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9311 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl132_ok : checkNarSlice certNarTbl 9406 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 9312 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 8) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9313 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9314 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 9612 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 8 0)))))))) (DF 8) (DF 8) (DF 2) (DF 2) (DF 8) (DF 8) (SB (SW 1452 0 1 0 0 [6,0,2,1,7,4])) (DF 2)) (DF 4) (SB (SW 7 0 0 0 0 [3,0])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 24 0 0 0 0 [3,0])) (DF 4)) (DF 0) (SB (SW 7 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 24 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl133_ok : checkNarSlice certNarTbl 9412 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 6267 2 0 1 0 [8,6,7,2,0,1,3,4])) (DG 2 1))) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))))) (DF 2) (SB (SW 1452 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))))))) (DF 8) (DF 2) (SB (SW 24 0 0 0 0 [6,0])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 1531 0 1 0 0 [6,0,2,1,7,4]))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))))))) (SB (SW 1928 0 1 0 0 [6,0,2,1,7,3,4,5])) (DF 2) (SB (SW 24 0 0 0 0 [6,0])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 1531 0 1 0 0 [6,0,2,1,7,4]))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl134_ok : checkNarSlice certNarTbl 9416 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0))))))) (DF 2) (DF 2) (SB (SW 1531 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0)) (DG 4 0)))))) (DF 8) (DF 2) (SB (SW 24 0 0 0 0 [6,0])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 1111 0 1 0 0 [6,0,7,4,5]))) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 1110 0 2 0 0 [3,0,1,2,4])) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 1 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)))))) (DF 2) (DF 2) (SB (SW 1111 0 1 0 0 [6,0,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 1532 0 2 0 0 [3,0,1,2,4,7])) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl135_ok : checkNarSlice certNarTbl 9419 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 6263 1 0 2 0 [4,3,5,0,2,7,6,8])) (DG 8 0))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 8) (DF 8) (DF 2) (DF 2) (DF 8) (DF 5) (SB (SW 1453 0 1 0 0 [6,0,1,7,4,5])) (DF 2)) (DF 1) (SB (SW 24 0 0 0 0 [3,0])) (DF 1) (DF 1) (SB (SW 1350 0 2 0 0 [3,0,2,4,7,6])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 4630 1 0 2 0 [4,3,5,0,7,6,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (SB (SW 1453 0 1 0 0 [6,0,1,7,4,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 9613 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DG 8 0))) (DG 4 0))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 5) (DF 8) (DF 2) (DF 2) (DF 8) (DF 5) (SB (SW 1350 0 1 0 0 [6,0,1,7,4,5])) (DF 2)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (SB (SW 1350 0 2 0 0 [3,0,2,4,7,6])) (DF 1)) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,3])) (DF 0))
]
private theorem sl136_ok : checkNarSlice certNarTbl 9422 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1110 0 1 0 0 [6,0,2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1532 0 2 0 0 [3,0,1,2,4,7]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0))))) (DF 2) (DF 2) (SB (SW 1532 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (SB (SW 1532 0 2 0 0 [3,0,1,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 1) (DN (SW 3356 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (DF 8) (DF 5) (DF 5) (DF 2) (DF 5) (DF 2) (DF 5) (DF 8)) (DF 4) (DF 4) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 976 1 2 0 0 [0,3,4,1,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6264 1 2 0 0 [4,5,3,8,6,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1087 1 0 0 0 [7,3,6,0,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 1087 2 0 0 0 [4,5,3,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1086 1 2 0 0 [0,3,2,4,1])) (DF 0))
]
private theorem sl137_ok : checkNarSlice certNarTbl 9425 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 6265 1 0 2 0 [4,3,5,1,0,2,6,8])) (DG 8 0))) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 1087 1 0 0 0 [7,3,6,0,2])) (DF 2)) (DF 1) (SB (SW 42 0 0 0 0 [3,0])) (DF 1) (DF 1) (SB (SW 1545 0 2 0 0 [3,0,1,2,4,7])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1087 1 2 0 0 [0,4,1,7,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 6266 1 0 2 0 [4,3,5,0,2,7,6,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 2) (SB (SW 1087 1 0 0 0 [7,3,6,0,2])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (SB (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1546 0 2 0 0 [3,0,1,2,4,7])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1546 1 2 0 0 [0,3,2,4,1,7])) (DF 0))
]
private theorem sl138_ok : checkNarSlice certNarTbl 9429 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0))) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (SB (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1545 0 2 0 0 [3,0,1,2,4,7])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1545 1 2 0 0 [0,3,2,4,1,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3361 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))) (DG 4 0))) (DG 0 0)))) (DF 2) (SB (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 2 0 0 0 [1,7,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 8) (DF 2) (SB (SW 38 0 0 0 0 [6,0])) (DF 2) (DF 8) (DF 2) (DF 2) (SB (SW 1545 0 1 0 0 [6,0,2,1,7,4]))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1123 0 2 0 0 [3,0,1,2,4])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1123 1 2 0 0 [0,3,2,4,1])) (DF 0))
]
private theorem sl139_ok : checkNarSlice certNarTbl 9432 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0))) (DG 0 0)))) (DF 2) (DF 2) (SB (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (SB (SW 1546 0 2 0 0 [3,0,1,2,4,7])) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1546 1 2 0 0 [0,3,2,4,1,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 2 1)) (BP 2 (DN (SW 3403 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 0)))) (DF 2) (SB (SW 179 1 0 0 0 [7,4,5])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 179 2 0 0 0 [4,7,6])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 179 1 0 0 0 [0,3,2])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (SB (SW 1123 0 1 0 0 [6,0,2,1,7]))) (DF 4) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1123 0 2 0 0 [3,0,1,2,4]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1130 1 2 0 0 [0,3,2,4,1])) (DF 0))
]
private theorem sl140_ok : checkNarSlice certNarTbl 9435 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0))) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (SB (SW 1123 0 1 0 0 [6,0,2,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 5) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 1546 0 2 0 0 [3,0,1,2,4,7]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 778 1 2 0 0 [0,1,7,5])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (SB (SW 1546 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (SB (SW 1546 0 2 0 0 [3,0,1,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,3,2,4,1,7])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (SB (SW 1546 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (SB (SW 1546 0 2 0 0 [3,0,1,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,3,2,4,1,7])) (DF 0))
]
private theorem sl141_ok : checkNarSlice certNarTbl 9438 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9583 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1086 0 1 0 0 [6,0,2,1,7])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9582 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1085 1 0 0 0 [7,4,6,0,2])) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1085 2 0 0 0 [4,7,3,0,1])) (DG 2 1)) (BP 2 (DG 6 0) (DG 2 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (SB (SW 1573 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (SB (SW 1573 0 2 0 0 [3,0,1,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (SB (SW 1573 1 2 0 0 [0,3,2,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl142_ok : checkNarSlice certNarTbl 9441 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (SB (SW 1927 0 1 0 0 [6,0,2,1,7,3,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1573 0 1 0 0 [6,0,2,1,7,4]))) (DF 1) (DF 1) (SB (SW 778 2 0 0 0 [4,3,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (SB (SW 778 2 1 0 0 [1,0,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (DG 0 0)) (DL 0))) (SB (SW 1578 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 778 1 0 0 0 [7,6,0,2]))) (SB (SW 1578 0 2 0 0 [3,1,2,4,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 778 2 0 0 0 [4,3,0,1]))) (DF 0) (DF 0) (SB (SW 1130 1 2 0 0 [0,3,2,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9422 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DN (SW 9423 1 0 2 0 [4,3,5,1,0,2,7,6,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 9428 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 6269 0 1 2 0 [0,1,2,4,5,6,7,8]))))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2)) (SB (SW 152 0 0 0 0 [3,1,0])) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl143_ok : checkNarSlice certNarTbl 9444 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9423 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6269 0 1 2 0 [0,1,2,4,5,6,7,8])) (DG 2 1)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1453 1 0 0 0 [7,4,3,6,0,2])) (DN (SW 1086 0 1 0 0 [6,0,2,1,7]))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2)) (DF 7) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9428 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 6269 0 1 2 0 [0,1,2,4,5,6,7,8])))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl144_ok : checkNarSlice certNarTbl 9447 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9429 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DN (SW 9430 1 0 2 0 [4,3,5,1,0,2,7,6,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 9430 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 6270 0 1 2 0 [0,1,2,3,4,5,7,8])))))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9430 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 6270 0 1 2 0 [0,1,2,3,4,5,7,8])) (DG 2 1))))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DN (SW 1087 0 1 0 0 [6,1,7,4,5])) (DN (SW 179 1 0 0 0 [7,4,5])))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl145_ok : checkNarSlice certNarTbl 9450 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9416 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DN (SW 9423 1 2 0 0 [4,5,3,7,8,6,1,2,0]))) (DG 5 0)) (BS 2 (BP 2 (DN (SW 9423 2 1 0 0 [8,7,6,5,4,3,2,1,0])) (DN (SW 6269 1 2 0 0 [4,5,3,8,6,1,2,0]))) (BP 2 (DG 8 0) (DG 8 0)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1452 1 2 0 0 [0,3,2,4,1,7])) (DN (SW 1453 1 2 0 0 [0,3,4,1,7,5]))) (DG 4 0)) (BS 2 (BP 2 (DN (SW 1453 2 1 0 0 [1,7,6,0,3,2])) (DN (SW 1086 1 2 0 0 [0,3,2,4,1]))) (BP 2 (DG 7 0) (DG 5 0)))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 463 2 0 0 0 [8,6,2]))) (DG 5 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 462 2 1 0 0 [8,7,5]))) (BP 2 (DG 2 1) (DG 8 0)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 38 2 0 0 0 [1,7]))) (DG 4 0)) (BS 2 (BP 2 (DR 1) (DN (SW 38 2 0 0 0 [1,7]))) (BP 2 (DR 1) (DG 7 0)))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl146_ok : checkNarSlice certNarTbl 9452 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 6246 2 0 1 0 [8,6,7,2,1,5,3,4]))) (DG 5 0)) (DG 4 0)) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 46 2 0 0 0 [1,7]))) (DG 4 0)) (DG 3 0)) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 450 1 2 0 0 [4,5,8])) (DG 2 1)) (DG 5 0)) (BS 2 (BP 2 (DN (SW 485 2 1 0 0 [8,7,5])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 39 2 0 0 0 [1,7])) (DR 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 39 2 0 0 0 [1,7])) (DR 1)) (BP 2 (DG 5 0) (DR 1)))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1))
]
private theorem sl147_ok : checkNarSlice certNarTbl 9454 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 6224 1 2 0 0 [4,5,3,8,6,1,2,0])) (DN (SW 6225 1 0 2 0 [4,3,5,1,0,2,6,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 9430 2 1 0 0 [8,7,6,5,4,3,2,1,0])) (DN (SW 6270 1 0 2 0 [4,3,5,1,0,2,6,8]))))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 1350 1 2 0 0 [0,3,4,1,7,5])) (DN (SW 179 2 0 0 0 [1,7,5])))) (BS 2 (DL 1) (BP 2 (DN (SW 1087 1 2 0 0 [0,4,1,7,5])) (DN (SW 179 2 0 0 0 [1,7,5]))))) (BP 1 (DG 3 0) (DG 2 0))))) (DF 0)) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 4617 1 0 2 0 [4,3,5,1,2,7,6]))) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 46 1 0 0 0 [0,3]))) (DG 4 0))) (BP 1 (DR 0) (DG 3 0))))) (DF 0)) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl148_ok : checkNarSlice certNarTbl 9456 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DG 0 0)) (DL 0))) (SB (SW 1461 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3377 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (DG 0 0)) (DL 0))) (SB (SW 1072 0 1 0 0 [6,0,7,4,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 1072 0 2 0 0 [3,0,4,7,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9476 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DG 8 0))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3330 2 0 1 0 [8,6,7,0,1,4])) (DG 8 0)))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 1265 1 0 0 0 [7,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2)) (SB (SW 153 0 0 0 0 [3,1,0])) (DF 4) (DF 1) (DF 1) (SB (SW 1441 0 2 0 0 [3,0,2,4,6,7])) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 9455 2 1 0 0 [8,7,6,5,4,3,2,1,0])))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3315 2 0 1 0 [8,6,7,0,1,4]))))) (BP 1 (DG 4 0) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)) (DF 7) (DF 4) (DF 1) (DF 1) (DF 7) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl149_ok : checkNarSlice certNarTbl 9459 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3330 2 0 1 0 [8,6,7,0,1,4])) (DG 8 0))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 1439 0 1 0 0 [6,2,1,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 6230 1 0 2 0 [4,3,5,1,0,2,6,8])) (DG 8 0)))) (BP 1 (DG 1 1) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 589 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2)) (SB (SW 1441 0 2 0 0 [3,0,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3327 2 1 0 0 [8,7,6,4,3,0])) (DG 8 0))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 607 1 0 0 0 [7,5,6,1])) (DF 2) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3312 2 1 0 0 [8,7,6,4,3,0])))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl150_ok : checkNarSlice certNarTbl 9463 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 4612 1 0 2 0 [4,3,5,1,0,6,8])) (DG 8 0))) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (SB (SW 1441 0 1 0 0 [6,0,1,7,5,4])) (DF 2) (DF 2) (DF 2) (DF 5) (DF 8) (DF 2)) (DF 1) (SB (SW 1441 0 2 0 0 [3,0,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 4596 2 0 1 0 [8,6,7,2,0,3,4])))) (DG 4 0))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 7) (DF 1) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3461 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl151_ok : checkNarSlice certNarTbl 9467 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 9415 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 9416 0 1 2 0 [0,1,2,3,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 9422 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 9423 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9422 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DN (SW 9423 1 0 2 0 [4,3,5,1,0,2,7,6,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 9428 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 6269 0 1 2 0 [0,1,2,4,5,6,7,8]))))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 8) (DF 2) (DF 2) (DF 8) (DF 8) (DF 8) (DF 2)) (SB (SW 1205 0 2 0 0 [3,1,2,4,5,6])) (DF 4) (SB (SW 989 0 2 0 0 [3,0,2,4,7])) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 49 2 0 0 0 [4,7]))) (SB (SW 1205 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (SB (SW 989 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9418 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 455 0 2 0 0 [0,2,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 828 0 1 0 0 [6,0,1,7,4])) (DF 2) (DF 2) (DF 8) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1928 0 1 0 0 [6,0,2,1,7,3,4,5])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl152_ok : checkNarSlice certNarTbl 9470 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9419 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 4 0) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1531 0 1 0 0 [6,0,2,1,7,4])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DN (SW 782 2 1 0 0 [8,7,5,4])) (DN (SW 463 1 2 0 0 [4,5,7]))))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 462 1 0 0 0 [4,3,1])) (DN (SW 462 1 0 0 0 [4,3,1]))))) (BP 1 (DG 1 1) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 8) (DF 2) (DF 2) (DF 5) (DF 5) (DF 8) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)) (SB (SW 77 1 0 0 0 [0,2,3])) (DF 0) (SB (SW 984 1 2 0 0 [0,3,4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 2 0 0 0 [1,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 9420 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 455 0 2 0 0 [0,2,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 1027 0 1 0 0 [6,0,1,7,4])) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl153_ok : checkNarSlice certNarTbl 9472 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9421 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 4 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1111 0 1 0 0 [6,0,7,4,5]))) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 450 0 1 0 0 [0,1,4])) (DN (SW 450 0 1 0 0 [0,1,4])))) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 460 2 1 0 0 [8,7,4])) (DN (SW 485 1 0 0 0 [4,3,1])))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 8) (DF 2) (DF 2) (DF 8) (DF 5) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 1173 1 2 0 0 [0,3,4,1,5,7])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl154_ok : checkNarSlice certNarTbl 9475 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 9424 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (DN (SW 6224 0 1 2 0 [0,1,2,4,5,6,7,8])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 6224 0 2 1 0 [0,2,1,8,7,3,5,4])) (DN (SW 6225 0 1 2 0 [0,1,2,3,4,5,7,8])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 9429 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (DN (SW 9430 1 0 2 0 [4,3,5,1,0,2,7,6,8])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 9430 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 6270 0 1 2 0 [0,1,2,3,4,5,7,8]))))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 8) (DF 2) (DF 2) (DF 8) (DF 5) (DF 8) (DF 2)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (SB (SW 1502 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (SB (SW 687 1 2 0 0 [0,3,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 9617 0 1 2 0 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl155_ok : checkNarSlice certNarTbl 9477 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9618 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 1130 0 1 0 0 [6,0,2,1,7])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 725 0 2 0 0 [3,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1569 0 2 0 0 [3,0,1,2,4,7]))) (SB (SW 725 1 2 0 0 [0,4,1,7])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1569 1 2 0 0 [0,3,2,4,1,7]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9619 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 5) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9620 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (SB (SW 1569 0 1 0 0 [6,0,2,1,7,4])) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1569 0 2 0 0 [3,0,1,2,4,7])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 1 2 0 0 [0,2,4,1,6,5])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 1 2 0 0 [0,2,4,1,6,5])))
]
private theorem sl156_ok : checkNarSlice certNarTbl 9479 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 9425 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 1110 0 1 0 0 [6,0,2,1,7])) (DG 5 0)) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 4) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 9426 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1532 0 1 0 0 [6,0,2,1,7,4]))) (DG 1 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DN (SW 1532 0 2 0 0 [3,0,1,2,4,7]))) (DG 2 0)) (DG 1 0)) (DL 3))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl157_ok : checkNarSlice certNarTbl 9482 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 9433 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9433 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DN (SW 9436 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 9433 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DN (SW 9436 1 0 2 0 [4,3,5,1,0,2,7,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9436 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 9621 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DN (SW 179 1 0 0 0 [7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 179 0 0 0 0 [6,0,2])) (DN (SW 179 0 0 0 0 [6,0,2]))))))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl158_ok : checkNarSlice certNarTbl 9484 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3357 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 9433 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9433 0 2 1 0 [0,2,1,6,8,7,3,5,4])) (DN (SW 9436 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9433 1 2 0 0 [4,5,3,7,8,6,1,2,0])) (DN (SW 9436 1 0 2 0 [4,3,5,1,0,2,7,6,8]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 9436 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (DN (SW 9621 0 1 2 0 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DN (SW 179 1 0 0 0 [7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 179 0 0 0 0 [6,0,2])) (DN (SW 179 0 0 0 0 [6,0,2]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1545 0 2 0 0 [3,0,1,2,4,7])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 179 0 0 0 0 [3,0,1])) (DN (SW 179 0 0 0 0 [3,0,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl159_ok : checkNarSlice certNarTbl 9485 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))))))) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 3420 1 0 2 0 [3,5,1,2,7,6]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 179 0 0 0 0 [6,0,2]))))))))) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 4) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl160_ok : checkNarSlice certNarTbl 9486 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,6,7,3,5])) (DN (SW 3420 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 3420 1 0 2 0 [3,5,1,2,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [6,7,2,1,5,3])) (DN (SW 3462 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (DL 7) (BP 1 (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DN (SW 179 1 0 0 0 [7,4,5])))) (BS 1 (DG 1 0) (BP 1 (DN (SW 179 0 0 0 0 [6,0,2])) (DN (SW 179 0 0 0 0 [6,0,2]))))))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl161_ok : checkNarSlice certNarTbl 9488 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 8 0) (DG 8 0)) (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,3,5,6,7])))) (BS 2 (DG 5 0) (BP 2 (DN (SW 3362 0 2 1 0 [2,1,6,7,3,5])) (DN (SW 3420 0 1 2 0 [1,2,3,5,6,7])))))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 3420 1 0 2 0 [3,5,1,2,7,6])))) (BS 2 (DG 2 0) (BP 2 (DN (SW 3420 2 0 1 0 [6,7,2,1,5,3])) (DN (SW 3463 0 1 2 0 [1,2,3,5,6,7]))))))))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 0 2 1 0 [2,1,6,7,3,5]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 3420 2 0 1 0 [6,7,2,1,5,3]))) (DG 2 0))))))) (DF 8) (DF 2) (DF 8) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3365 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl162_ok : checkNarSlice certNarTbl 9489 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DN (SW 3368 0 1 2 0 [1,2,3,5,6,7])) (DG 2 1)) (BP 2 (DG 8 0) (DG 2 1))) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))) (DG 1 0))))) (DF 8) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 3420 1 0 2 0 [3,5,1,2,7,6]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4]))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DN (SW 179 0 0 0 0 [6,0,2]))) (DG 1 0))))))) (DF 4) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl163_ok : checkNarSlice certNarTbl 9492 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3362 0 2 1 0 [2,1,6,7,3,5])) (DN (SW 3420 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 3420 1 0 2 0 [3,5,1,2,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 3420 2 0 1 0 [6,7,2,1,5,3])) (DN (SW 3462 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (BS 1 (BP 1 (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4])) (DN (SW 179 1 0 0 0 [7,4,5]))) (DG 1 0)) (BS 1 (BP 1 (DN (SW 179 0 0 0 0 [6,0,2])) (DN (SW 179 0 0 0 0 [6,0,2]))) (DG 1 0))))))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (DL 3) (BP 0 (BS 2 (BP 2 (DN (SW 1545 0 2 0 0 [3,0,1,2,4,7])) (DN (SW 179 2 0 0 0 [4,7,6]))) (DG 2 0)) (BS 2 (BP 2 (DN (SW 179 0 0 0 0 [3,0,1])) (DN (SW 179 0 0 0 0 [3,0,1]))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl164_ok : checkNarSlice certNarTbl 9495 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3367 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 2593 0 1 2 0 [1,2,5,6,7]))) (BP 2 (DN (SW 3366 0 1 2 0 [1,2,3,5,6,7])) (DG 8 0))) (BS 2 (DG 5 0) (DG 5 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 685 0 1 0 0 [6,0,1,7])) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 8 0)) (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2])))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2]))))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7]))))))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl165_ok : checkNarSlice certNarTbl 9496 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3359 0 1 2 0 [1,2,3,5,6,7])) (DN (SW 3362 0 1 2 0 [1,2,3,5,6,7]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2])) (DN (SW 3420 1 0 2 0 [3,5,1,2,7,6]))) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 7) (BP 1 (DG 1 1) (DN (SW 1545 0 1 0 0 [6,0,2,1,7,4])))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DN (SW 179 0 0 0 0 [6,0,2]))))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7])) (DN (SW 179 2 0 0 0 [1,7,5]))) (DL 1))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3357 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 3362 1 2 0 0 [5,3,7,6,1,2]))) (DG 2 0))))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 1545 1 2 0 0 [0,3,2,4,1,7]))) (DL 1))))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl166_ok : checkNarSlice certNarTbl 9498 sl166 = true := rfl

theorem nar_part18_ok : ∀ i, 9000 ≤ i → i < 9500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 9263
  · 
    by_cases h1 : i < 9138
    · 
      by_cases h2 : i < 9096
      · 
        by_cases h3 : i < 9051
        · 
          by_cases h4 : i < 9024
          · 
            by_cases h5 : i < 9008
            · 
              by_cases h6 : i < 9003
              · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 9003; omega)
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 9008; omega)
            · 
              by_cases h7 : i < 9012
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 9012; omega)
              · 
                by_cases h8 : i < 9018
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 9018; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 9024; omega)
          · 
            by_cases h9 : i < 9038
            · 
              by_cases h10 : i < 9029
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 9029; omega)
              · 
                by_cases h11 : i < 9034
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 9034; omega)
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 9038; omega)
            · 
              by_cases h12 : i < 9042
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 9042; omega)
              · 
                by_cases h13 : i < 9046
                · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 9046; omega)
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 9051; omega)
        · 
          by_cases h14 : i < 9071
          · 
            by_cases h15 : i < 9059
            · 
              by_cases h16 : i < 9055
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 9055; omega)
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 9059; omega)
            · 
              by_cases h17 : i < 9063
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 9063; omega)
              · 
                by_cases h18 : i < 9067
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 9067; omega)
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 9071; omega)
          · 
            by_cases h19 : i < 9086
            · 
              by_cases h20 : i < 9077
              · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 9077; omega)
              · 
                by_cases h21 : i < 9082
                · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 9082; omega)
                · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 9086; omega)
            · 
              by_cases h22 : i < 9089
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 9089; omega)
              · 
                by_cases h23 : i < 9092
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 9092; omega)
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 9096; omega)
      · 
        by_cases h24 : i < 9121
        · 
          by_cases h25 : i < 9110
          · 
            by_cases h26 : i < 9101
            · 
              by_cases h27 : i < 9098
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 9098; omega)
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 9101; omega)
            · 
              by_cases h28 : i < 9104
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 9104; omega)
              · 
                by_cases h29 : i < 9107
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 9107; omega)
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 9110; omega)
          · 
            by_cases h30 : i < 9117
            · 
              by_cases h31 : i < 9113
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 9113; omega)
              · 
                by_cases h32 : i < 9116
                · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 9116; omega)
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 9117; omega)
            · 
              by_cases h33 : i < 9118
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 9118; omega)
              · 
                by_cases h34 : i < 9119
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 9119; omega)
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 9121; omega)
        · 
          by_cases h35 : i < 9127
          · 
            by_cases h36 : i < 9124
            · 
              by_cases h37 : i < 9123
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 9123; omega)
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 9124; omega)
            · 
              by_cases h38 : i < 9125
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 9125; omega)
              · 
                by_cases h39 : i < 9126
                · exact (by omega : 9125 = i) ▸ st_9125_ok
                · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 9127; omega)
          · 
            by_cases h40 : i < 9131
            · 
              by_cases h41 : i < 9129
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 9129; omega)
              · 
                by_cases h42 : i < 9130
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 9130; omega)
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 9131; omega)
            · 
              by_cases h43 : i < 9133
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 9133; omega)
              · 
                by_cases h44 : i < 9136
                · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 9136; omega)
                · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 9138; omega)
    · 
      by_cases h45 : i < 9210
      · 
        by_cases h46 : i < 9164
        · 
          by_cases h47 : i < 9146
          · 
            by_cases h48 : i < 9141
            · 
              by_cases h49 : i < 9140
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 9140; omega)
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 9141; omega)
            · 
              by_cases h50 : i < 9142
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 9142; omega)
              · 
                by_cases h51 : i < 9144
                · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 9144; omega)
                · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 9146; omega)
          · 
            by_cases h52 : i < 9155
            · 
              by_cases h53 : i < 9148
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 9148; omega)
              · 
                by_cases h54 : i < 9151
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 9151; omega)
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 9155; omega)
            · 
              by_cases h55 : i < 9158
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 9158; omega)
              · 
                by_cases h56 : i < 9160
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 9160; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 9164; omega)
        · 
          by_cases h57 : i < 9189
          · 
            by_cases h58 : i < 9174
            · 
              by_cases h59 : i < 9168
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 9168; omega)
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 9174; omega)
            · 
              by_cases h60 : i < 9180
              · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 9180; omega)
              · 
                by_cases h61 : i < 9185
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 9185; omega)
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 9189; omega)
          · 
            by_cases h62 : i < 9201
            · 
              by_cases h63 : i < 9193
              · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 9193; omega)
              · 
                by_cases h64 : i < 9197
                · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 9197; omega)
                · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 9201; omega)
            · 
              by_cases h65 : i < 9205
              · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 9205; omega)
              · 
                by_cases h66 : i < 9207
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 9207; omega)
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 9210; omega)
      · 
        by_cases h67 : i < 9240
        · 
          by_cases h68 : i < 9222
          · 
            by_cases h69 : i < 9215
            · 
              by_cases h70 : i < 9212
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 9212; omega)
              · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 9215; omega)
            · 
              by_cases h71 : i < 9217
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 9217; omega)
              · 
                by_cases h72 : i < 9219
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 9219; omega)
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 9222; omega)
          · 
            by_cases h73 : i < 9229
            · 
              by_cases h74 : i < 9224
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 9224; omega)
              · 
                by_cases h75 : i < 9227
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 9227; omega)
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 9229; omega)
            · 
              by_cases h76 : i < 9233
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 9233; omega)
              · 
                by_cases h77 : i < 9237
                · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 9237; omega)
                · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 9240; omega)
        · 
          by_cases h78 : i < 9250
          · 
            by_cases h79 : i < 9243
            · 
              by_cases h80 : i < 9242
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 9242; omega)
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 9243; omega)
            · 
              by_cases h81 : i < 9244
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 9244; omega)
              · 
                by_cases h82 : i < 9246
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 9246; omega)
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 9250; omega)
          · 
            by_cases h83 : i < 9260
            · 
              by_cases h84 : i < 9255
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 9255; omega)
              · 
                by_cases h85 : i < 9259
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 9259; omega)
                · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 9260; omega)
            · 
              by_cases h86 : i < 9261
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 9261; omega)
              · 
                by_cases h87 : i < 9262
                · exact (by omega : 9261 = i) ▸ st_9261_ok
                · exact (by omega : 9262 = i) ▸ st_9262_ok
  · 
    by_cases h88 : i < 9351
    · 
      by_cases h89 : i < 9289
      · 
        by_cases h90 : i < 9274
        · 
          by_cases h91 : i < 9268
          · 
            by_cases h92 : i < 9265
            · 
              by_cases h93 : i < 9264
              · exact (by omega : 9263 = i) ▸ st_9263_ok
              · exact (by omega : 9264 = i) ▸ st_9264_ok
            · 
              by_cases h94 : i < 9266
              · exact (by omega : 9265 = i) ▸ st_9265_ok
              · 
                by_cases h95 : i < 9267
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 9267; omega)
                · exact (by omega : 9267 = i) ▸ st_9267_ok
          · 
            by_cases h96 : i < 9271
            · 
              by_cases h97 : i < 9269
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 9269; omega)
              · 
                by_cases h98 : i < 9270
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 9270; omega)
                · exact (by omega : 9270 = i) ▸ st_9270_ok
            · 
              by_cases h99 : i < 9272
              · exact (by omega : 9271 = i) ▸ st_9271_ok
              · 
                by_cases h100 : i < 9273
                · exact (by omega : 9272 = i) ▸ st_9272_ok
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 9274; omega)
        · 
          by_cases h101 : i < 9280
          · 
            by_cases h102 : i < 9276
            · 
              by_cases h103 : i < 9275
              · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 9275; omega)
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 9276; omega)
            · 
              by_cases h104 : i < 9277
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 9277; omega)
              · 
                by_cases h105 : i < 9278
                · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 9278; omega)
                · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 9280; omega)
          · 
            by_cases h106 : i < 9286
            · 
              by_cases h107 : i < 9282
              · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 9282; omega)
              · 
                by_cases h108 : i < 9284
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 9284; omega)
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 9286; omega)
            · 
              by_cases h109 : i < 9287
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 9287; omega)
              · 
                by_cases h110 : i < 9288
                · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 9288; omega)
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 9289; omega)
      · 
        by_cases h111 : i < 9306
        · 
          by_cases h112 : i < 9294
          · 
            by_cases h113 : i < 9291
            · 
              by_cases h114 : i < 9290
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 9290; omega)
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 9291; omega)
            · 
              by_cases h115 : i < 9292
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 9292; omega)
              · 
                by_cases h116 : i < 9293
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 9293; omega)
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 9294; omega)
          · 
            by_cases h117 : i < 9301
            · 
              by_cases h118 : i < 9296
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 9296; omega)
              · 
                by_cases h119 : i < 9299
                · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 9299; omega)
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 9301; omega)
            · 
              by_cases h120 : i < 9302
              · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 9302; omega)
              · 
                by_cases h121 : i < 9304
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 9304; omega)
                · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 9306; omega)
        · 
          by_cases h122 : i < 9321
          · 
            by_cases h123 : i < 9311
            · 
              by_cases h124 : i < 9309
              · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 9309; omega)
              · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 9311; omega)
            · 
              by_cases h125 : i < 9313
              · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 9313; omega)
              · 
                by_cases h126 : i < 9316
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 9316; omega)
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 9321; omega)
          · 
            by_cases h127 : i < 9335
            · 
              by_cases h128 : i < 9326
              · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 9326; omega)
              · 
                by_cases h129 : i < 9330
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 9330; omega)
                · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 9335; omega)
            · 
              by_cases h130 : i < 9341
              · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 9341; omega)
              · 
                by_cases h131 : i < 9346
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 9346; omega)
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 9351; omega)
    · 
      by_cases h132 : i < 9447
      · 
        by_cases h133 : i < 9412
        · 
          by_cases h134 : i < 9378
          · 
            by_cases h135 : i < 9363
            · 
              by_cases h136 : i < 9357
              · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 9357; omega)
              · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 9363; omega)
            · 
              by_cases h137 : i < 9369
              · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 9369; omega)
              · 
                by_cases h138 : i < 9373
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 9373; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 9378; omega)
          · 
            by_cases h139 : i < 9394
            · 
              by_cases h140 : i < 9382
              · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 9382; omega)
              · 
                by_cases h141 : i < 9388
                · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 9388; omega)
                · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 9394; omega)
            · 
              by_cases h142 : i < 9400
              · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 9400; omega)
              · 
                by_cases h143 : i < 9406
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 9406; omega)
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 9412; omega)
        · 
          by_cases h144 : i < 9429
          · 
            by_cases h145 : i < 9419
            · 
              by_cases h146 : i < 9416
              · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 9416; omega)
              · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 9419; omega)
            · 
              by_cases h147 : i < 9422
              · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 9422; omega)
              · 
                by_cases h148 : i < 9425
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 9425; omega)
                · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 9429; omega)
          · 
            by_cases h149 : i < 9438
            · 
              by_cases h150 : i < 9432
              · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 9432; omega)
              · 
                by_cases h151 : i < 9435
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 9435; omega)
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 9438; omega)
            · 
              by_cases h152 : i < 9441
              · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 9441; omega)
              · 
                by_cases h153 : i < 9444
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 9444; omega)
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 9447; omega)
      · 
        by_cases h154 : i < 9477
        · 
          by_cases h155 : i < 9459
          · 
            by_cases h156 : i < 9452
            · 
              by_cases h157 : i < 9450
              · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 9450; omega)
              · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 9452; omega)
            · 
              by_cases h158 : i < 9454
              · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 9454; omega)
              · 
                by_cases h159 : i < 9456
                · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 9456; omega)
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 9459; omega)
          · 
            by_cases h160 : i < 9470
            · 
              by_cases h161 : i < 9463
              · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 9463; omega)
              · 
                by_cases h162 : i < 9467
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 9467; omega)
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 9470; omega)
            · 
              by_cases h163 : i < 9472
              · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 9472; omega)
              · 
                by_cases h164 : i < 9475
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 9475; omega)
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 9477; omega)
        · 
          by_cases h165 : i < 9488
          · 
            by_cases h166 : i < 9484
            · 
              by_cases h167 : i < 9479
              · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 9479; omega)
              · 
                by_cases h168 : i < 9482
                · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 9482; omega)
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 9484; omega)
            · 
              by_cases h169 : i < 9485
              · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 9485; omega)
              · 
                by_cases h170 : i < 9486
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 9486; omega)
                · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 9488; omega)
          · 
            by_cases h171 : i < 9495
            · 
              by_cases h172 : i < 9489
              · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 9489; omega)
              · 
                by_cases h173 : i < 9492
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 9492; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 9495; omega)
            · 
              by_cases h174 : i < 9496
              · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 9496; omega)
              · 
                by_cases h175 : i < 9498
                · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 9498; omega)
                · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 9500; omega)

end NarP18

end XYXAvoid
