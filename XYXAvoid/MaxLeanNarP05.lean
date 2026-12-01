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
# Shared Narayana Library Verification Part 5 (states 2500..2999)
-/

@[expose] public section

namespace XYXAvoid

section NarP05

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
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 420 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 415 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 415 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 45 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 416 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 30 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 0))) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (SB (SW 42 2 0 0 0 [2,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2))
]
private theorem sl0_ok : checkNarSlice certNarTbl 2500 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 397 0 2 0 0 [0,1,3]))) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 1) (DG 4 0)))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 174 0 0 0 0 [0,1,3]))) (DG 2 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 397 0 2 0 0 [0,1,3]))) (DG 3 0)))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 4) (BP 1 (DG 2 1) (DN (SW 174 0 0 0 0 [0,1,3])))) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 396 0 1 0 0 [0,1,2])) (DG 4 1)) (DG 3 0)) (BS 2 (DG 4 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 396 0 1 0 0 [0,1,2]))) (DG 3 0)) (BS 2 (DG 4 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DN (SW 174 0 0 0 0 [0,1,3])) (DG 4 0)) (DG 2 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 2505 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 397 0 1 0 0 [0,1,2]))) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 174 0 0 0 0 [0,1,3]))) (DG 2 0)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 2 (BP 2 (DG 3 1) (DN (SW 174 0 0 0 0 [0,1,2]))) (DG 3 0)) (DG 2 0)))) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 2504 0 1 2 0 [0,1,2,3,4])) (DG 2 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 0) (BP 0 (BS 2 (DL 2) (BP 2 (DN (SW 42 2 0 0 0 [2,4])) (DR 2))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 1) (DG 2 0))) (DG 1 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 4 0)) (DG 1 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 3 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 3 0))))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 2509 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 245 0 2 0 0 [0,2,4])) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DN (SW 245 0 2 0 0 [0,2,4])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 473 0 2 0 0 [1,2,3])) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 149 2 0 0 0 [1,1,3])) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 245 0 2 0 0 [0,2,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 149 2 0 0 0 [3,3,4])) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 149 2 0 0 0 [1,1,3])) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 4) (BP 2 (DG 3 1) (DN (SW 245 0 1 0 0 [0,1,2])))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 149 1 0 0 0 [0,0,1])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 3 1) (BP 2 (DG 2 1) (DG 4 0))) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 0)))) (DG 1 0))))) (DF 1) (DF 1) (SB (SW 42 2 0 0 0 [2,4])) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 42 2 0 0 0 [2,4]))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 4) (DN (SW 747 0 1 0 0 [0,1,2,3]))) (DL 4))) (DG 2 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 2514 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2515 0 2 1 0 [0,2,1,4,3]))))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DN (SW 2186 0 2 1 0 [0,2,1,3])) (DG 2 1)))))))) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 4 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 66 0 0 0 0 [1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 400 0 1 0 0 [3,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,1])) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 42 2 0 0 0 [2,3])) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2503 0 1 2 0 [0,1,2,3,4]))) (DL 4)) (DG 3 0)) (BP 1 (DG 3 0) (DG 3 0))) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2 2 0 0 0 [1,3])) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 2519 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0))) (BP 1 (DG 1 1) (DG 2 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 670 1 2 0 0 [0,1,2,3])) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 2 0))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 1 0) (DG 1 0))))) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 215 0 1 0 0 [0,1])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 1) (BP 1 (DG 3 0) (DR 1))) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DL 3) (DG 1 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 0) (DG 4 0)) (DG 3 1)) (BS 2 (DG 3 1) (DG 3 1))) (BP 0 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (DG 3 1)) (DG 1 0)))) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (BS 2 (BP 2 (DG 4 1) (DN (SW 412 1 0 0 0 [3,0,1]))) (DG 4 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 2525 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 4) (DN (SW 747 0 1 0 0 [0,1,2,3]))) (DL 4))) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 406 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 406 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2184 0 1 2 0 [0,1,2,4])) (DG 4 1)) (DG 3 0)) (BS 2 (DG 4 0) (DG 3 0))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 0 1 0 0 [0,1,3])) (DN (SW 404 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl6_ok : checkNarSlice certNarTbl 2532 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 4 0) (DN (SW 432 0 1 0 0 [0,1,3]))) (BP 2 (DG 4 0) (DG 4 0)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 4) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [2,0]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 432 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1)))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 0) (DN (SW 432 0 1 0 0 [0,1,2]))) (BP 2 (DG 4 0) (DG 4 0)))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [1,0]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 432 0 1 0 0 [0,1,2])) (DG 3 0)) (BP 2 (DG 4 0) (DG 3 0)))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 1) (DF 1) (DF 2) (DF 2) (DF 2) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 432 0 1 0 0 [0,1,2]))) (BP 2 (DG 4 0) (DG 4 0))) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 432 0 1 0 0 [0,1,2])) (DG 3 0)) (BP 2 (DG 4 0) (DG 3 0))) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl7_ok : checkNarSlice certNarTbl 2537 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 432 0 1 0 0 [0,1,2])) (DG 3 0)) (BP 2 (DG 4 0) (DG 3 0)))) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (SB (SW 6 0 0 0 0 [0,3]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2291 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (BP 2 (DG 4 0) (DG 3 1))) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2292 0 1 2 0 [0,1,2,3,4])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 449 0 1 0 0 [0,1,3]))) (BP 2 (DG 2 1) (DG 4 0))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2534 0 2 1 0 [0,2,1,4,3]))) (BP 2 (DG 2 1) (DG 4 0))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 220 0 2 0 0 [0,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 2543 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 220 0 1 0 0 [0,1])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (DG 0 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 221 0 2 0 0 [0,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 221 0 1 0 0 [0,1])) (DG 2 1))) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl9_ok : checkNarSlice certNarTbl 2549 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 456 0 2 0 0 [0,2,4])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 456 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1979 1 2 0 0 [3,4,2])) (DG 2 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2548 0 1 2 0 [0,1,2,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DN (SW 2548 0 1 2 0 [0,1,2,3,4]))))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (SB (SW 58 0 0 0 0 [1,0])) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl10_ok : checkNarSlice certNarTbl 2556 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DN (SW 2548 0 1 2 0 [0,1,2,3,4])))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2548 0 1 2 0 [0,1,2,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 1979 0 2 1 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [0,2,3])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 0 (DG 0 0) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 217 0 2 0 0 [0,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl11_ok : checkNarSlice certNarTbl 2561 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 454 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 3 0)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 217 0 2 0 0 [0,2])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 217 0 1 0 0 [0,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 467 0 2 0 0 [0,2,4]))) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (DG 3 0)))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 42 0 0 0 0 [4,0]))) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 461 0 1 0 0 [0,1,3])) (DN (SW 461 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl12_ok : checkNarSlice certNarTbl 2566 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 0 1 0 0 [0,1,3])) (DG 4 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2051 0 1 2 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 2565 0 1 2 0 [0,1,2,3,4])) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 45 1 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 45 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 2571 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 464 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 464 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (DL 2) (BP 0 (DG 0 0) (DG 0 0))))) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 53 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 53 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 482 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (BP 0 (DG 0 0) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 2576 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 482 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0)) (DF 0) (DF 0) (SB (SW 388 0 2 0 0 [2,1,4])) (DF 0) (DF 0) (DF 0) (SB (SW 405 0 2 0 0 [2,1,3])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 226 2 0 0 0 [3,1,0])) (DF 0) (DF 0) (SB (SW 353 0 2 0 0 [2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 510 1 2 0 0 [2,3,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 510 1 2 0 0 [2,3,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 2582 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 285 2 1 0 0 [1,4,0])) (DF 0) (DF 0) (SB (SW 285 2 1 0 0 [1,4,0])) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 303 0 1 0 0 [3,0,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 303 0 1 0 0 [3,0,4]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 510 1 2 0 0 [2,3,4])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2228 0 1 2 0 [0,1,2,3])))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (DN (SW 2610 1 2 0 0 [3,2,4,0,1]))))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 3) (DF 0)) (DF 0) (SB (SW 307 2 1 0 0 [1,0,3])) (DF 0) (DF 0) (SB (SW 216 1 2 0 0 [0,3])) (DF 0) (SB (SW 433 1 2 0 0 [0,2,3])) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 2587 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2601 0 2 1 0 [1,0,3,4,2])) (DG 1 1)) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 2 0) (DG 0 1)))) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 2 0) (DN (SW 430 0 1 0 0 [3,0,4])))))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 2230 2 0 1 0 [3,4,1,0]))))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (BS 2 (DG 1 0) (BP 2 (DN (SW 2231 0 2 1 0 [1,0,3,4])) (DG 1 1)))))))) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 2 0) (DG 0 1)))) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 2 0) (DN (SW 430 0 1 0 0 [3,0,4])))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 2590 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2612 0 2 1 0 [1,0,3,4,2])) (DG 1 1)) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (DL 4))) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (SB (SW 259 0 1 0 0 [3,0,4])) (DF 1) (DF 1) (SB (SW 259 0 1 0 0 [3,0,4])) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 225 0 2 0 0 [2,3,4])) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl18_ok : checkNarSlice certNarTbl 2593 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2601 0 2 1 0 [1,0,3,4,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DN (SW 430 0 1 0 0 [3,0,4])) (DG 0 1))))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 2610 0 2 1 0 [1,0,4,2,3])))) (DG 0 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (DL 2) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 691 2 0 0 0 [3,2,1,0])))))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 418 1 2 0 0 [0,3,4])) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,3,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 353 0 2 0 0 [2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl19_ok : checkNarSlice certNarTbl 2596 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 2608 0 2 1 0 [1,0,4,2,3]))))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 216 0 2 0 0 [2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1962 1 0 2 0 [2,1])) (DG 1 1)))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 2597 0 1 2 0 [0,1,2,3,4])) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 430 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 389 1 0 0 0 [4,2,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 292 1 0 0 0 [4,2,0])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl20_ok : checkNarSlice certNarTbl 2600 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2026 1 2 0 0 [3,2,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2025 1 2 0 0 [3,2,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)))))) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 389 2 0 0 0 [3,4,0])) (DG 1 1)) (DG 1 0))) (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 2609 0 2 1 0 [1,0,4,2,3])))) (DG 0 1)))))) (DF 0) (SB (SW 433 0 2 0 0 [2,0,1])) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 252 0 1 0 0 [3,0,4])) (DF 1) (DF 1))
]
private theorem sl21_ok : checkNarSlice certNarTbl 2604 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2601 0 2 1 0 [1,0,3,4,2])) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DN (SW 430 0 1 0 0 [3,0,4])) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2250 0 2 1 0 [1,0,3,4])) (DG 1 1)) (BP 2 (DN (SW 2241 0 2 1 0 [1,0,3,4])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 333 1 0 0 0 [4,3,0])) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 2036 2 0 1 0 [3,4,0]))) (BP 2 (DG 1 1) (DN (SW 2035 2 0 1 0 [3,4,0])))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (TR (D (BS 0 (DL 3) (BP 0 (BS 1 (DG 0 0) (BP 1 (DN (SW 501 0 1 0 0 [1,0,2])) (DG 0 1))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DN (SW 2076 2 0 1 0 [3,4,0])) (DG 1 1)) (BP 2 (DN (SW 2072 2 0 1 0 [3,4,0])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (SB (SW 691 1 0 0 0 [4,3,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DL 4)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 2607 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 2607 1 2 0 0 [3,2,4,0,1])))))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 2597 0 1 2 0 [0,1,2,3,4])) (DG 1 1)))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 285 0 1 0 0 [3,0,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (SB (SW 319 0 1 0 0 [3,0,4])) (DF 1) (DF 1) (SB (SW 319 0 1 0 0 [3,0,4])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 375 0 2 0 0 [2,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 293 0 2 0 0 [2,1,3])))
]
private theorem sl23_ok : checkNarSlice certNarTbl 2611 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 1) (DN (SW 2265 0 1 2 0 [0,1,2,3,5]))) (DG 5 0))) (DL 4)) (DG 1 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 3 1) (DN (SW 380 1 2 0 0 [0,3,1]))) (DG 3 0))) (DL 2)))) (DF 0)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 551 0 2 0 0 [0,1,3,5])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 551 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 238 0 1 0 0 [0,1,2])) (DG 3 1)) (BP 2 (DN (SW 238 0 1 0 0 [0,1,2])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 70 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3)) (DF 2) (SB (SW 70 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (SB (SW 70 0 0 0 0 [0,4,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0))
]
private theorem sl24_ok : checkNarSlice certNarTbl 2616 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2601 0 2 1 0 [2,1,4,5,3])) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DN (SW 430 0 1 0 0 [4,1,5])))))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2145 0 2 1 0 [0,2,1,5]))) (BP 2 (DG 2 1) (DN (SW 2233 2 1 0 0 [5,4,3,1])))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 3 1)) (BP 2 (DG 2 1) (DG 3 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DL 3)) (DG 1 0))))) (DF 1) (DF 3) (DF 1)) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 106 0 0 0 0 [4,0,4])) (DG 1 1)) (DL 5)) (DG 2 0)) (DL 4))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DG 2 1)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 2) (DF 0))
]
private theorem sl25_ok : checkNarSlice certNarTbl 2619 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 5 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,4,1])) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 5 1) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 92 1 0 0 0 [3,5,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 0 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2914 0 1 2 0 [0,1,2,3,4,5])) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl26_ok : checkNarSlice certNarTbl 2621 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 300 2 0 0 0 [3,5,4])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (SB (SW 92 2 0 0 0 [3,2,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 3 1))) (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 3 1)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 3 1))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 4) (DF 2) (DF 5) (DF 2) (DF 3) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 4 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 4 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 4 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (SB (SW 39 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2026 1 2 0 0 [4,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2025 1 2 0 0 [4,3,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 389 2 0 0 0 [4,5,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 5) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 2625 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2281 2 1 0 0 [3,5,4,2,0])) (DG 4 0)) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2104 2 1 0 0 [3,5,4,2])) (DG 4 0)) (DL 3)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2726 2 0 1 0 [3,4,5,0,1,2])) (DG 4 0)) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 516 0 2 0 0 [0,1,3,5]))))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (DG 3 0) (BP 2 (DG 5 0) (DN (SW 516 0 1 0 0 [0,1,2,4]))))))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 0) (DN (SW 516 0 2 0 0 [0,1,3,5]))) (DG 3 0))))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 2629 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2616 0 1 2 0 [0,1,2,3,4,5])) (DG 5 1)) (DG 3 0)) (DR 4)) (DG 2 0))))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 6 2 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0))) (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 21 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (SB (SW 5 2 0 0 0 [4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 5 2 0 0 0 [4,5]))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 2634 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2136 0 1 2 0 [0,1,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 2 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 2 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 293 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 3) (DF 1)) (SB (SW 99 0 0 0 0 [4,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 817 0 1 0 0 [0,4,1,5,3]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0))))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))
]
private theorem sl30_ok : checkNarSlice certNarTbl 2640 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0))))) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 1 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 4 0) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 293 0 1 0 0 [0,1,2])) (DG 4 0)) (BP 2 (DN (SW 293 0 1 0 0 [0,1,2])) (DG 4 0))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (BP 2 (DG 5 0) (DG 4 0))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DG 4 0) (DG 4 0))) (DR 2)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DG 4 0) (DG 4 0))) (DR 2))) (DR 0)))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 83 0 0 0 0 [0,3,3])) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 292 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 83 0 0 0 0 [0,3,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1))
]
private theorem sl31_ok : checkNarSlice certNarTbl 2644 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2729 2 0 1 0 [4,5,0,1,2,3])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 29 2 0 0 0 [3,2])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 650 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 9 1 0 0 0 [0,3])) (DF 0) (DF 0) (SB (SW 582 1 2 0 0 [0,4,1,1])) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 606 1 0 0 0 [3,4,0,1])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 4) (DF 1) (DF 3) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 42 0 0 0 0 [0,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 30 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 2647 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 650 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 4 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 4 0)) (DG 1 0)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 167 1 0 0 0 [0,2,3])) (DR 1)) (DL 1)) (DG 3 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 84 0 0 0 0 [0,5,2])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 99 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2324 1 2 0 0 [3,4,5,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 260 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 41 0 0 0 0 [0,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 260 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 683 0 2 0 0 [0,3,2,4])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl33_ok : checkNarSlice certNarTbl 2650 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 260 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 41 0 0 0 0 [0,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 29 1 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 260 1 0 0 0 [2,3,0])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 26 2 0 0 0 [3,4])) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2142 0 1 2 0 [0,3,4,5])) (DG 4 0)) (DG 5 1)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (DG 4 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (SB (SW 531 0 1 0 0 [0,4,1,2])) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 290 2 0 0 0 [3,4,0])) (DG 4 0)) (DG 5 1)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 29 1 0 0 0 [2,4])) (DF 3) (DF 4) (DF 3))
]
private theorem sl34_ok : checkNarSlice certNarTbl 2654 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2294 1 0 2 0 [2,3,0,5,4])) (DG 4 0)) (DL 4)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 491 2 1 0 0 [3,4,2])) (DG 3 0)) (DL 3)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (BP 2 (DN (SW 653 0 2 0 0 [0,3,4,5])) (DG 4 0))) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (BP 2 (DG 4 0) (DG 4 0))) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 0)) (BP 2 (DN (SW 653 0 2 0 0 [0,2,3,5])) (DG 3 0))) (DR 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 3 0)) (BP 2 (DG 4 0) (DG 3 0))) (DR 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (BP 2 (DG 3 0) (DG 3 0))) (DR 1)) (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (BP 2 (DG 3 0) (DG 3 0))) (DR 1))) (DR 0)))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (DG 2 0)) (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (DG 4 0)))))) (DF 3) (SB (SW 38 1 0 0 0 [5,4])) (DF 3) (DF 3) (SB (SW 38 1 0 0 0 [5,4])) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 2) (DF 4) (DF 2) (DF 5) (DF 4)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 2658 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 4 0)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 4 0))) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 3 0)) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 7 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 7 1 0 0 0 [5,3]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 3 0)))))) (SB (SW 4 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 4 1 0 0 0 [5,3]))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 3 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 3 0)) (BS 2 (DG 2 0) (BP 2 (DN (SW 2231 0 2 1 0 [2,1,4,5])) (DG 2 1)))))))) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DN (SW 430 0 1 0 0 [4,1,5])))))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 2662 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2612 0 2 1 0 [2,1,4,5,3])) (DG 2 1)) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (DL 5))) (DL 4)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2011 0 2 1 0 [2,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2007 0 2 1 0 [2,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 264 1 0 0 0 [3,4,1]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0))) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 2666 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DR 3)) (BP 2 (DN (SW 323 2 0 0 0 [3,4,0])) (DR 3))) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DR 3)) (BP 2 (DN (SW 322 2 0 0 0 [3,4,0])) (DR 3))) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (BS 2 (DG 5 1) (DG 5 1))) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 92 0 0 0 0 [0,4,1])) (DF 5) (DF 5) (DF 4) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 3 0)) (DG 4 0)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2214 0 1 2 0 [2,3,4,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 5 0) (DG 2 1)) (DG 2 0)))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 2 (DL 5) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 2670 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2019 1 0 2 0 [4,5,2])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2374 0 2 1 0 [0,2,3,4,5])) (DG 2 1)) (DG 5 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 4) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (SB (SW 233 0 2 0 0 [3,2,5])) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 325 0 1 0 0 [4,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 0 1 0 0 [1,2,3])) (DG 4 1)) (DL 5)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 455 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))) (DL 4))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 4)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl39_ok : checkNarSlice certNarTbl 2675 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DG 5 0) (DN (SW 545 0 2 0 0 [0,1,3,5]))) (BP 2 (DG 5 0) (DG 5 0)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (SB (SW 4 0 0 0 0 [0,3])) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3)) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 545 0 1 0 0 [0,1,2,4]))) (BP 2 (DG 5 0) (DG 5 0)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 4 0 0 0 0 [0,3])) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 44 1 0 0 0 [0,2]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 545 0 2 0 0 [0,1,3,5])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1)))) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DL 5))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl40_ok : checkNarSlice certNarTbl 2680 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (SB (SW 4 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 545 0 2 0 0 [0,1,3,5])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 545 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 2805 2 0 1 0 [5,0,1,2,4,3]))) (DG 4 0))))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 455 0 1 0 0 [1,2,3]))) (DL 5)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl41_ok : checkNarSlice certNarTbl 2684 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 543 0 1 0 0 [0,1,2,3]))) (DG 4 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 127 0 0 0 0 [3,0,1])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 217 0 1 0 0 [1,2])) (DG 4 1))) (DG 2 1))) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 544 0 1 0 0 [0,1,2,3])) (DG 5 0)) (DL 4)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 544 0 1 0 0 [0,1,2,3])) (DG 4 0)) (BP 2 (DG 5 0) (DG 4 0))) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 466 0 2 0 0 [1,3,5]))) (DG 3 0)) (BS 2 (DG 4 0) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (SB (SW 99 0 0 0 0 [0,5,1])) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl42_ok : checkNarSlice certNarTbl 2689 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 2 0 0 [4,5])) (DN (SW 461 0 1 0 0 [1,2,4]))) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 439 2 0 0 0 [3,4,1])) (DR 3)) (DL 3)) (BS 2 (BP 2 (DN (SW 439 2 0 0 0 [3,4,1])) (DR 3)) (DL 3))) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 468 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 251 1 0 0 0 [2,3,1])) (DG 5 0)) (DL 4))) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 99 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (BP 2 (DN (SW 251 1 0 0 0 [2,3,1])) (DG 4 0)))) (DL 2)) (BS 1 (DG 3 1) (DL 2))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (SB (SW 99 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (SB (SW 99 0 0 0 0 [0,2,1])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl43_ok : checkNarSlice certNarTbl 2694 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 454 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 2 0) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,5])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 4) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 4 1)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 1 2 0 0 [2,3,5])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 1 1)) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 461 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 464 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 3 0))) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2))
]
private theorem sl44_ok : checkNarSlice certNarTbl 2699 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 4 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 469 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 4 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 397 1 2 0 0 [3,4,5]))) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 174 1 0 0 0 [3,4,5])) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 398 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DG 5 0) (DG 5 0))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 3) (DF 1) (DF 1) (DF 3) (DF 3) (DF 4) (DF 1))
]
private theorem sl45_ok : checkNarSlice certNarTbl 2704 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 458 1 2 0 0 [3,4,5])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (SB (SW 198 0 0 0 0 [0,4,4,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (SB (SW 491 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 244 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 4 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 583 0 2 0 0 [0,2,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2089 0 1 2 0 [1,2,4])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl46_ok : checkNarSlice certNarTbl 2708 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 241 0 2 0 0 [0,2,5]))) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 241 0 2 0 0 [0,2,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 284 1 2 0 0 [2,3,5]))) (DG 3 0)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2271 0 2 1 0 [0,2,1,5,3])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 243 0 2 0 0 [0,2,5])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 2 0 0 0 [4,5,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl47_ok : checkNarSlice certNarTbl 2714 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2594 0 1 2 0 [1,2,3,4,5])) (DG 2 1)) (BP 2 (DN (SW 1997 0 1 2 0 [1,4,5])) (DG 2 1))) (BS 2 (DG 3 0) (DG 3 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (SB (SW 865 0 1 0 0 [0,4,2,1,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 259 0 1 0 0 [4,1,5])) (DG 3 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 484 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2211 0 2 1 0 [2,1,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 109 0 0 0 0 [0,4,4])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl48_ok : checkNarSlice certNarTbl 2720 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2841 2 0 1 0 [3,4,5,0,1,2])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 109 0 0 0 0 [0,3,3])) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 249 2 1 0 0 [4,5,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 249 2 1 0 0 [4,5,2])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [4,2])) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DN (SW 7 1 0 0 0 [4,2])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2210 0 2 1 0 [2,1,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 1) (DG 3 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 6 2 0 0 0 [3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 106 1 0 0 0 [0,1,0])))
]
private theorem sl49_ok : checkNarSlice certNarTbl 2724 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 0) (DG 3 0))) (DG 1 0))) (DL 0))) (SB (SW 19 0 0 0 0 [0,4])) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2333 2 0 1 0 [3,4,5,0,1])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2333 2 0 1 0 [3,4,5,0,1])) (DG 2 1)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 36 2 0 0 0 [3,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 109 0 0 0 0 [0,3,3])) (DF 2) (DF 3) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2983 0 1 2 0 [0,1,2,3,4,5]))) (DG 2 0))))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 251 1 2 0 0 [2,3,5])) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DN (SW 273 1 2 0 0 [2,3,5])) (DG 3 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 49 2 0 0 0 [2,4])) (DF 1) (DF 1) (DF 2) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 2729 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 240 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 43 2 0 0 0 [3,4])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [5,3])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 2103 0 1 2 0 [0,2,3,4])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2278 0 1 2 0 [0,2,3,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 2103 0 1 2 0 [0,2,4,5])) (DG 4 1)) (DG 4 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 284 2 1 0 0 [4,5,2])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl51_ok : checkNarSlice certNarTbl 2734 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 514 2 1 0 0 [4,5,2,3])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2055 2 0 1 0 [4,1,2])) (DG 2 1)) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 2) (DL 3)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (DG 1 0)) (DR 3)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 398 2 1 0 0 [3,5,4])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 71 2 0 0 0 [3,2,5])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (BP 2 (DN (SW 402 2 1 0 0 [3,5,4])) (DG 4 0))) (BS 2 (DG 4 1) (DG 4 1)))) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (DG 2 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 3) (DF 1) (DF 1) (DF 2))
]
private theorem sl52_ok : checkNarSlice certNarTbl 2739 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2278 0 1 2 0 [0,1,3,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 2103 0 1 2 0 [0,1,4,5])) (DG 4 1)) (DG 4 0))) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2325 1 0 2 0 [1,3,2,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [5,3])) (DG 3 1)) (DG 3 0))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 283 2 0 0 0 [3,4,0])) (DR 3)) (DL 3))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl53_ok : checkNarSlice certNarTbl 2744 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (DG 2 0) (BS 2 (DG 3 1) (BP 2 (DN (SW 414 1 2 0 0 [1,4,5])) (DG 3 0)))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 4) (SB (SW 17 0 0 0 0 [0,3])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 414 1 2 0 0 [1,4,5])) (DG 3 0)) (DG 3 1))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 4) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (DG 2 0) (BS 2 (BP 2 (DN (SW 413 1 2 0 0 [1,4,5])) (DG 3 0)) (DG 3 1))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 4) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2673 0 1 2 0 [0,1,2,3,4,5])) (DG 3 1)) (DG 5 1)) (BS 2 (DG 5 1) (DG 5 1))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 5) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 2) (DF 4) (DF 2) (DF 4) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2127 1 2 0 0 [3,4,5,1])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 3))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 4) (DF 3) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5))
]
private theorem sl54_ok : checkNarSlice certNarTbl 2749 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (BS 2 (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,4]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DN (SW 516 0 1 0 0 [0,1,2,4]))))) (DL 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 284 2 0 0 0 [4,5,1])) (DG 5 0)) (DL 4))) (DG 2 0))) (DL 0))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 462 0 1 0 0 [1,2,3])) (DR 4)) (DL 4)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1979 1 2 0 0 [4,5,2])) (DG 2 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 61 1 0 0 0 [3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 5) (DF 1) (DF 4) (DF 1) (DF 4) (DF 5)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2620 0 2 1 0 [0,2,1,5,3,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (SB (SW 1138 0 2 0 0 [3,0,1,2,4,5])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl55_ok : checkNarSlice certNarTbl 2754 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 456 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 583 1 2 0 0 [0,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 488 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 927 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 482 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 4 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 928 1 2 0 0 [0,1,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 458 2 1 0 0 [5,3,2])) (DG 3 1)) (DG 4 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 925 1 2 0 0 [0,1,2,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 2759 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (SB (SW 556 0 1 0 0 [3,0,4,2])) (DF 3) (DF 3) (SB (SW 34 1 0 0 0 [1,4])) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 522 0 1 0 0 [0,1,2,4])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 524 0 1 0 0 [0,1,2,4])) (DG 5 1))) (DG 4 0))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2631 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 3 0)) (DR 4)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2632 0 1 2 3 [0,1,2,3,4,5])) (DG 5 0)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl57_ok : checkNarSlice certNarTbl 2765 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 39 0 0 0 0 [5,1])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 227 0 1 0 0 [0,1,2])) (DR 4))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 597 0 1 0 0 [0,1,2,4])) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (BP 2 (DN (SW 461 1 0 0 0 [5,4,1])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DN (SW 77 0 0 0 0 [0,1,3]))) (DG 2 0)) (DR 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 5 0) (BP 2 (DG 5 1) (DN (SW 810 0 1 0 0 [0,1,2,3,4]))))) (DG 2 0)) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl58_ok : checkNarSlice certNarTbl 2771 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 811 0 1 0 0 [0,1,2,3,4]))) (DL 5)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DN (SW 39 0 0 0 0 [3,1]))) (DL 4)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 525 0 2 0 0 [0,1,3,4])) (DR 3))) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 55 2 0 0 0 [3,5])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 104 0 0 0 0 [0,3,1])) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (BS 2 (DG 5 0) (BP 2 (DN (SW 228 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 4) (BP 2 (DN (SW 78 0 0 0 0 [0,1,2])) (DG 3 1))) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (SB (SW 55 1 0 0 0 [4,5])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DG 5 0)) (DL 3)) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 229 0 1 0 0 [0,1,2]))) (DL 3)) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DN (SW 78 0 0 0 0 [0,1,2]))) (DL 3)) (DR 0)) (DL 0)))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl59_ok : checkNarSlice certNarTbl 2776 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DN (SW 308 2 1 0 0 [4,5,2])) (DG 3 1)) (DG 3 0))) (DL 2)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 0) (DG 5 0)) (BS 2 (BP 2 (DG 5 1) (DN (SW 236 0 1 0 0 [0,3,4]))) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 233 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 236 0 1 0 0 [0,3,4])) (DG 2 1)) (DG 2 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2019 1 0 2 0 [4,5,2])) (DG 2 1)) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl60_ok : checkNarSlice certNarTbl 2780 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2019 1 0 2 0 [3,5,2])) (DG 2 1)) (DG 5 0))) (BP 1 (DG 1 1) (DG 4 0))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 12 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2011 2 0 1 0 [4,5,1])) (DR 3)) (BP 2 (DN (SW 2007 2 0 1 0 [4,5,1])) (DR 3))) (BS 2 (DG 5 1) (DG 5 1)))) (DR 0)) (DL 0))) (DF 1) (SB (SW 12 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 483 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 2) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 14 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 13 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl61_ok : checkNarSlice certNarTbl 2785 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 1) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (SB (SW 13 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 4 1)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 1 2 0 0 [0,2,4])) (DG 2 1)) (BP 2 (DG 3 0) (DG 2 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2065 0 1 2 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1004 1 2 0 0 [2,0,3,4,1])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 231 0 2 0 0 [0,2,5]))) (BP 2 (DG 2 1) (DG 5 0))) (DG 1 1)) (BP 1 (DG 4 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 38 2 0 0 0 [1,4]))) (BP 2 (DR 1) (DG 4 0))) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 231 0 2 0 0 [0,2,5]))) (DL 4)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 2 0 0 0 [1,3,4])) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 2790 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2026 2 0 1 0 [4,5,1])) (DG 3 1))) (DR 2)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2025 2 0 1 0 [4,5,1])) (DG 3 1))) (DR 2))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 12 0 0 0 0 [0,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 231 0 1 0 0 [0,1,3]))) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1003 1 2 0 0 [0,2,3,1,4])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 2 0 0 0 0 [0,5]))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 38 1 0 0 0 [0,2])) (DR 1)) (DG 3 0))) (BP 1 (DR 0) (DG 2 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl63_ok : checkNarSlice certNarTbl 2795 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [5,3]))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 38 1 0 0 0 [0,2])) (DR 1)) (DG 3 0))) (BP 1 (DR 0) (DG 2 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 5 1))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [5,3]))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 38 1 0 0 0 [0,2])) (DR 1)) (DG 4 1))) (BP 1 (DR 0) (DG 2 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 5 0))) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 153 1 0 0 0 [3,4,5]))) (DL 3)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl64_ok : checkNarSlice certNarTbl 2798 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 231 0 1 0 0 [0,1,3]))) (DG 4 0))) (DL 2)) (DR 0)) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,3])) (DG 4 1)) (DG 4 0))) (DL 2)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 2 0 0 0 0 [0,5]))) (DL 2)) (DR 0)) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 231 0 1 0 0 [0,1,3])) (DR 4)) (DL 4))) (DL 2)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 91 1 0 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 230 2 0 0 0 [4,5,0])) (DG 3 1))) (DR 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 230 2 0 0 0 [4,5,0])) (DR 4))) (DR 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 12 0 0 0 0 [0,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl65_ok : checkNarSlice certNarTbl 2801 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 497 1 2 0 0 [2,3,5])) (DG 3 1))) (DR 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 524 1 2 0 0 [1,2,3,5])) (DG 5 0))) (DR 1))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 12 0 0 0 0 [0,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2673 0 1 2 3 [0,1,2,3,4,5])) (DG 3 1)) (DG 5 1)) (BS 2 (DG 5 1) (DG 5 1))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DG 4 0) (DG 4 0))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2127 1 2 0 0 [3,4,5,1])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 5) (DF 0) (DF 1) (DF 0) (DF 0) (DF 5)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,3])) (DG 5 0)) (DL 4)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 684 0 1 0 0 [4,1,2,3])) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,3])) (DN (SW 452 0 1 0 0 [1,2,3]))) (BP 2 (DG 5 0) (DG 5 0))) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl66_ok : checkNarSlice certNarTbl 2805 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,3])) (DG 4 0)) (DL 4)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2200 0 1 2 0 [1,2,4,5])) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2225 1 0 2 0 [4,5,1,2])) (DG 2 1)) (DG 5 0)) (DR 3)) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (SB (SW 99 1 0 0 0 [0,2,3])) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1987 0 1 2 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 328 0 1 0 0 [0,1,3])) (DG 2 1)) (DL 5)) (DG 1 1)) (DL 3))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (SB (SW 12 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2223 1 0 2 0 [3,5,1,2])) (DG 2 1)) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2236 0 2 1 0 [2,1,3,5])) (DG 2 1)) (DG 2 0))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 619 2 1 0 0 [5,2,4,3])) (DG 4 1)) (DL 5)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 2) (DL 3)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl67_ok : checkNarSlice certNarTbl 2810 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 1004 1 2 0 0 [0,2,3,1,4]))),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2620 0 2 1 0 [0,2,1,5,3,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 380 0 2 0 0 [3,2,4]))) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (DG 3 0) (DG 2 1)))) (DL 0))) (SB (SW 21 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)) (SB (SW 42 2 0 0 0 [2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 284 2 0 0 0 [4,5,1])) (DG 5 0)) (DL 4)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 284 1 0 0 0 [2,3,1])) (DG 4 1)) (DG 4 0)) (DG 3 0)) (DL 2))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl68_ok : checkNarSlice certNarTbl 2815 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 284 1 0 0 0 [2,3,1]))) (DL 4)) (DG 3 0)) (DL 2))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DN (SW 284 1 0 0 0 [2,3,1])) (DG 3 0)) (DL 2))) (DL 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 284 1 0 0 0 [2,3,1])) (DG 4 0)) (DG 4 1)) (DG 3 0)) (DL 2))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 284 1 0 0 0 [2,3,1])) (DG 4 0)) (DG 4 1)) (DG 3 0)) (DL 2))) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2024 1 2 0 0 [3,4,1])) (DG 3 1)) (DG 3 0)) (BS 2 (BP 2 (DN (SW 1978 2 0 1 0 [5,4,1])) (DG 3 1)) (DG 3 0))) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 4) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DN (SW 2275 0 1 2 0 [0,1,3,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [3,1])) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4))
]
private theorem sl69_ok : checkNarSlice certNarTbl 2821 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 327 2 1 0 0 [3,5,2])) (DR 3)) (DL 3))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DN (SW 4 1 0 0 0 [0,1])) (DR 2)) (DL 2))) (DL 0)))) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2024 2 0 1 0 [4,1,3])) (DN (SW 419 1 2 0 0 [2,3,5]))) (BP 2 (DG 5 0) (DG 5 0))) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 4) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 2 1 0 0 [3,5,2])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 39 1 0 0 0 [0,1])) (DR 2)) (DL 2)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 417 1 2 0 0 [1,3,5])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DR 1)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 4) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 421 1 2 0 0 [1,4,5])) (DN (SW 423 1 2 0 0 [1,4,5]))) (BP 2 (DG 5 0) (DG 5 0))) (DR 1)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 3) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3))
]
private theorem sl70_ok : checkNarSlice certNarTbl 2826 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 422 1 2 0 0 [1,4,5])) (DG 3 0)) (BP 2 (DG 5 0) (DG 3 0))) (DR 1)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 3) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 2 1)) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 0)) (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 0)) (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 2 1)) (BP 1 (BS 2 (DG 5 1) (DG 5 1)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DG 2 1)) (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DG 2 1))) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl71_ok : checkNarSlice certNarTbl 2831 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 5 0) (DG 2 0)) (DG 4 0)))) (BP 0 (BS 1 (DL 3) (BP 1 (DG 1 1) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))))) (DF 5) (DF 2) (SB (SW 177 1 0 0 0 [3,4,5])) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 5 0) (DG 4 0)))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))))))) (DF 0) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (SB (SW 70 1 0 0 0 [2,0,3]))) (DF 3) (DF 4) (DF 1) (DF 1) (DF 3) (DF 3) (DF 5) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 304 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 4) (DF 2) (DF 2) (SB (SW 24 1 0 0 0 [5,3])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 328 2 1 0 0 [1,4,0])) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 1 1)) (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl72_ok : checkNarSlice certNarTbl 2837 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 40 2 0 0 0 [4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 503 0 1 0 0 [1,2,4])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 138 0 0 0 0 [0,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 3 0) (DG 3 0))))) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DG 3 1) (DN (SW 503 0 1 0 0 [1,2,4])))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 220 0 2 0 0 [1,3])) (DG 3 1))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (SB (SW 961 0 1 0 0 [0,1,3,2,4])) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 0 1 0 0 [1,2,3])) (DG 5 0)) (DG 5 1)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 5) (DF 5) (DF 4) (SB (SW 955 0 1 0 0 [0,4,1,2,3])) (DF 4) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl73_ok : checkNarSlice certNarTbl 2841 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 0 1 0 0 [1,2,3])) (DN (SW 503 0 1 0 0 [1,2,3]))) (DG 5 1)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (SB (SW 545 0 1 0 0 [4,1,2,3])) (DF 5) (DF 5) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 503 0 1 0 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 4)))) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 0 1 0 0 [1,2,3])) (DG 4 0)) (DG 4 1)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (BP 2 (DN (SW 503 0 1 0 0 [1,2,3])) (DG 4 0))) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 4 0)) (DG 2 1)) (DG 2 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 5) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 3 1) (DG 3 1))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 5) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl74_ok : checkNarSlice certNarTbl 2846 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (TR (D (BS 0 (DL 5) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 4) (DF 1) (SB (SW 262 0 2 0 0 [3,2,5])) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 2319 0 1 2 0 [0,1,2,3,4]))) (BP 2 (DG 5 0) (DG 5 0)))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (SB (SW 38 0 0 0 0 [0,3])) (DF 5) (DF 3) (DF 3) (DF 5) (DF 5) (DF 5) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (SB (SW 56 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2317 0 1 2 0 [0,1,2,3,4]))) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 5) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 5) (BP 1 (DN (SW 42 1 0 0 0 [5,4])) (DG 2 1))) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2318 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 2851 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DN (SW 2318 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 1))) (BS 1 (DG 2 0) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 395 1 0 0 0 [3,2,1])) (DR 4))) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 2768 0 1 2 0 [0,1,2,3,4,5]))))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (BP 2 (DG 2 1) (DG 5 1)))) (BP 1 (DG 1 1) (DG 4 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (DG 1 1) (BS 2 (DG 3 0) (DG 4 1)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DG 4 0) (DN (SW 2795 0 1 2 0 [0,1,2,3,4,5]))))))) (DL 0))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 2855 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (DL 5) (BP 2 (DN (SW 602 0 1 0 0 [0,1,3,4])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DN (SW 602 0 1 0 0 [0,1,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 602 0 1 0 0 [0,1,2,3]))) (DG 4 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 273 0 1 0 0 [0,1,3]))) (DG 4 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 602 0 1 0 0 [0,1,2,3])))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 5) (BP 2 (DG 4 1) (DN (SW 273 0 1 0 0 [0,1,3])))) (DG 1 1)))) (DL 0))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl77_ok : checkNarSlice certNarTbl 2860 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (BP 2 (DN (SW 466 1 0 0 0 [4,3,1])) (DG 2 1))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 397 1 2 0 0 [3,4,5]))) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (DN (SW 174 1 0 0 0 [3,4,5])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 466 1 0 0 0 [4,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 396 1 0 0 0 [2,4,3]))) (DL 5)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 273 0 1 0 0 [0,1,4]))) (DL 5)) (DG 1 1)))) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl78_ok : checkNarSlice certNarTbl 2864 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1996 0 1 2 0 [1,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 1) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 259 0 1 0 0 [4,1,5])) (DR 5)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1996 0 1 2 0 [1,4,5])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 1) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 259 0 1 0 0 [4,1,5])) (DR 5)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2001 0 1 2 0 [1,2,5])) (DN (SW 2112 1 0 2 0 [3,4,5,2]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 466 1 0 0 0 [4,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 273 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 594 1 2 0 0 [0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))
]
private theorem sl79_ok : checkNarSlice certNarTbl 2868 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 439 2 1 0 0 [3,5,2])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 439 2 1 0 0 [3,5,2])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2780 0 1 2 0 [0,1,2,3,4,5])) (DG 5 0)) (DG 2 0)) (DR 3)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2780 1 0 2 0 [2,3,4,0,1,5])) (DG 5 0)) (DG 4 0)) (DR 2)) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 30 1 0 0 0 [1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2780 0 2 1 0 [0,2,1,4,5,3]))) (DG 2 0)) (DG 3 0)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 22 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 22 2 0 0 0 [3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4))
]
private theorem sl80_ok : checkNarSlice certNarTbl 2872 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 599 0 1 0 0 [0,2,2,3]))) (DG 4 0))))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DL 3) (BP 2 (DG 4 0) (DN (SW 2786 0 1 2 0 [0,1,2,3,4,5]))))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 599 0 2 0 0 [0,4,4,5]))))) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 643 0 2 0 0 [0,2,3,4])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 573 1 2 0 0 [2,3,4,5]))) (DL 5)) (DG 1 1)) (DL 2))) (DL 0))) (SB (SW 38 1 0 0 0 [2,4])) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4)) (SB (SW 181 1 0 0 0 [0,0,1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 42 0 0 0 0 [0,1])) (DF 2) (DF 2) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (SB (SW 71 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 2877 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0))) (DG 1 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 5 0)) (DG 4 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 4 0))) (DG 1 1)))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 4 0)) (DG 4 1)) (DG 1 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 69 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl82_ok : checkNarSlice certNarTbl 2882 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 5) (DN (SW 2298 0 1 2 0 [0,1,2,3,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 5 0) (DN (SW 2299 0 1 2 0 [0,1,2,3,5]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 256 0 2 0 0 [0,2,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 5 1) (DG 2 0)) (BS 2 (BP 2 (DN (SW 250 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 2107 0 1 2 0 [0,1,4,5])) (DR 4)) (DG 5 1))) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 2106 0 1 2 0 [0,1,4,5])) (DR 4)) (DL 4))) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl83_ok : checkNarSlice certNarTbl 2887 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (DG 4 1))) (DG 1 0))) (DL 0))) (DF 5) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (DG 4 1))) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 91 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 250 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 5 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 0) (SB (SW 12 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 573 1 0 0 0 [1,3,2,0]))) (BP 2 (DG 5 0) (DG 5 0))) (DG 2 0)) (DL 1))) (DL 0))) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 38 1 0 0 0 [1,4])) (DF 5) (DF 4) (DF 4) (DF 5) (DF 5) (DF 5) (DF 4)) (SB (SW 56 2 0 0 0 [2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 5 0) (DN (SW 573 1 0 0 0 [1,3,2,0])))) (DG 2 0)) (DL 1))) (DL 0))) (SB (SW 38 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 5) (DF 5) (DF 4)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl84_ok : checkNarSlice certNarTbl 2893 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DR 1) (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 747 1 2 0 0 [1,3,4,5]))))))) (DL 0))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 3 1)) (BP 2 (DN (SW 588 0 1 0 0 [0,1,2,4])) (DG 3 1))) (DG 2 1))) (DR 0)) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 3) (BP 1 (BS 2 (BP 2 (DR 5) (DN (SW 588 0 1 0 0 [0,1,2,4]))) (DL 5)) (DG 2 1))) (DR 0)) (DL 0))) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 1)) (BP 1 (BS 2 (DL 4) (BP 2 (DN (SW 2116 0 1 2 0 [0,2,3,5])) (DG 5 0))) (DG 2 1))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 263 0 2 0 0 [0,2,3]))) (DL 3)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DL 3)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1)) (SB (SW 26 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl85_ok : checkNarSlice certNarTbl 2899 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 262 0 1 0 0 [0,1,4])) (DG 2 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0))) (BP 1 (BS 2 (BP 2 (DN (SW 2118 0 2 1 0 [0,2,3,5])) (DG 2 1)) (DG 5 0)) (BS 2 (DG 5 0) (DG 5 0)))) (DR 0)) (DL 0))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DN (SW 263 0 1 0 0 [0,1,2]))) (DG 4 0))) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)))) (DR 0)) (DL 0))) (SB (SW 26 0 0 0 0 [0,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 26 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 263 0 1 0 0 [0,1,2]))))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1))))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 2110 0 2 1 0 [0,2,1,5]))) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 600 0 1 0 0 [4,0,1,5]))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2111 0 2 1 0 [0,2,1,5])) (DG 4 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 2904 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2285 2 0 1 0 [3,4,5,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 11 0 0 0 0 [0,1])) (DR 2)) (DL 2)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2307 0 1 2 0 [0,1,2,3,4])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (SB (SW 26 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2001 0 1 2 0 [1,2,4])) (DG 5 0)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 620 1 2 0 0 [2,3,4,5])) (DR 5)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 479 1 2 0 0 [2,3,5])) (DG 5 0)) (DG 3 0)) (DG 2 0)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 479 1 2 0 0 [1,2,4])) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 2909 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 2120 0 2 1 0 [0,2,1,4]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (SB (SW 69 0 0 0 0 [3,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (DL 3) (DL 0)))) (DF 1) (DF 4) (DF 1)) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 5 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (SB (SW 131 0 0 0 0 [0,3,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 91 1 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 4 0)) (DG 4 1)) (BS 2 (DG 4 1) (DG 4 1))) (BP 1 (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (DG 4 1)) (BS 2 (DG 4 1) (DG 4 1))))) (DF 4) (SB (SW 9 0 0 0 0 [2,1])) (DF 4) (DF 2) (SB (SW 30 0 0 0 0 [0,2])) (DF 2) (DF 4) (DF 4)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 5 0) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 661 2 1 0 0 [1,4,3,2])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DN (SW 2334 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (DL 5))) (BP 1 (DG 4 0) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 4 0) (DG 4 0)))) (DL 0))) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (SB (SW 38 0 0 0 0 [0,2])) (DF 4) (DF 2) (DF 2) (DF 4) (DF 4) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl88_ok : checkNarSlice certNarTbl 2914 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2334 0 2 1 0 [0,1,3,2,5])) (DG 3 1)) (BP 2 (DG 5 0) (DG 3 1))) (DG 2 1)) (DL 4)) (BS 1 (DG 2 0) (DL 4))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 5) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 2337 0 1 2 0 [0,1,2,4,5]))) (DL 4)) (DG 2 1)) (DL 3)) (BS 1 (DG 2 0) (DL 3))) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 4) (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (BS 1 (BP 1 (DR 4) (BS 2 (DG 3 0) (DG 3 0))) (DG 2 0))) (DL 0))) (SB (SW 61 0 0 0 0 [1,2])) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,4])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 4) (DL 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl89_ok : checkNarSlice certNarTbl 2919 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (DL 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 2 0 0 0 [5,4,1])) (DG 4 0)) (DG 4 1)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 452 2 0 0 0 [5,4,1])) (DG 4 0)) (DG 4 1)) (BS 2 (DG 4 1) (DG 4 1))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 3) (DL 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl90_ok : checkNarSlice certNarTbl 2923 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 621 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 2 0 0 [1,3,5])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (SB (SW 31 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 452 0 1 0 0 [1,2,3]))) (DG 5 1)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 82 0 0 0 0 [4,0,1])) (DF 4) (DF 4) (SB (SW 31 0 0 0 0 [0,4])) (DF 4) (DF 5) (DF 4) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2066 0 2 1 0 [2,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 4 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 32 0 0 0 0 [0,1])) (DF 1) (DF 1) (SB (SW 352 2 0 0 0 [4,3,2])) (DF 1) (DF 4) (DF 1)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl91_ok : checkNarSlice certNarTbl 2928 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 2225 0 1 2 0 [1,2,4,5])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 32 0 0 0 0 [0,1])) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 5)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 308 1 0 0 0 [3,4,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 140 1 0 0 0 [0,2,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 283 1 0 0 0 [2,3,0])) (DG 4 0)) (DG 4 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 5) (DF 4) (SB (SW 36 1 0 0 0 [2,5])) (DF 4) (DF 4) (DF 5)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 140 1 0 0 0 [0,1,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl92_ok : checkNarSlice certNarTbl 2933 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 334 0 2 0 0 [0,4,5])) (DG 3 1)) (DG 4 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 140 1 0 0 0 [0,1,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (SB (SW 37 1 0 0 0 [2,3])) (DF 3) (DF 4) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 308 1 0 0 0 [2,3,0]))) (DG 5 1)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 672 0 1 0 0 [0,5,1,2])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4)) (SB (SW 140 1 0 0 0 [0,1,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 308 1 2 0 0 [2,3,4]))) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 672 0 1 0 0 [0,4,1,2])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 140 1 0 0 0 [0,1,0])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2126 2 0 1 0 [3,5,4,2])) (DG 2 1)) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (SB (SW 31 2 0 0 0 [3,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 33 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl93_ok : checkNarSlice certNarTbl 2938 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 505 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 344 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2022 0 2 1 0 [2,1,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 584 0 2 0 0 [3,2,4,5])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 33 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (DG 2 0))))) (DL 0))) (SB (SW 66 1 0 0 0 [3,4])) (DF 2) (DF 2) (DF 4) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (SB (SW 400 1 2 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 400 1 2 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 620 0 1 0 0 [0,1,2,3])) (DR 4)) (BP 2 (DN (SW 278 2 0 0 0 [4,5,1])) (DR 4))) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (SB (SW 1010 0 1 0 0 [0,4,1,2,3])) (DF 4) (DF 4) (SB (SW 140 0 0 0 0 [4,0,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl94_ok : checkNarSlice certNarTbl 2943 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 479 2 0 0 0 [5,4,1])) (DG 5 0)) (DL 4)) (DR 3)) (DG 2 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 5 0)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 5) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 140 1 0 0 0 [0,2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 625 0 1 0 0 [0,1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (BP 1 (DG 4 0) (DG 2 1))) (DG 1 0)) (DL 0))) (DF 1) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2331 1 0 2 0 [3,0,1,2,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (TR (D (BS 1 (DL 0) (DL 2)))) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (BP 1 (DG 5 0) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 5) (DF 5) (DF 2) (DF 2) (DF 5) (DF 4) (DF 5) (DF 2)) (DF 3) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 146 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (SB (SW 147 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 3) (DF 4) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl95_ok : checkNarSlice certNarTbl 2948 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 147 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 3) (DF 4) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 3) (DF 4) (DF 4) (DF 5) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 4 0)) (BP 1 (DG 4 0) (BS 2 (DG 5 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 4 0) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (SB (SW 66 1 0 0 0 [4,5])) (DF 2) (DF 2) (DF 5) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 2) (DF 1) (SB (SW 400 1 2 0 0 [0,3,4])) (DF 0) (DF 0) (DF 2)) (DF 4) (DF 4) (DF 1) (DF 1) (DF 4) (DF 3) (DF 4) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 1966 2 0 1 0 [4,5])) (DG 3 1)) (BP 2 (DN (SW 238 0 2 0 0 [0,1,3])) (DG 3 1))) (DG 2 1))) (DG 1 0)))) (DF 2) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 2 0) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (BP 2 (DG 5 0) (DG 5 0)) (DG 4 1))) (DL 2))) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (SB (SW 62 2 0 0 0 [3,2])) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1))
]
private theorem sl96_ok : checkNarSlice certNarTbl 2954 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2096 2 1 0 0 [3,5,4,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2257 2 1 0 0 [3,5,0,2,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 1) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 5 1) (DG 2 0))) (DG 1 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 0) (DF 4) (DF 0) (DF 2) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 3 1) (DN (SW 2404 0 1 2 0 [0,2,3,4,5]))) (DG 3 0))))) (DL 1))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 2396 0 1 2 0 [0,1,2,4,5]))))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 2022 2 1 0 0 [5,4,2]))) (DG 4 1)) (DR 1)) (DG 2 1))) (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (DR 1)) (DG 2 1))))) (SB (SW 1031 1 2 0 0 [0,1,2,4,3])) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (DG 3 0) (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 516 0 1 0 0 [0,1,2,3]))))))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl97_ok : checkNarSlice certNarTbl 2959 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DR 3) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 40 0 0 0 0 [0,5])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2326 1 0 2 0 [1,3,2,4,5])) (DG 4 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (DL 1))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1))))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 61 1 0 0 0 [2,1])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 5)) (DF 3) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DR 1) (DG 2 0)))) (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DR 1) (BS 2 (DG 4 0) (BP 2 (DR 5) (DN (SW 747 1 2 0 0 [1,3,4,5]))))))))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 5) (DF 4)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 428 1 2 0 0 [1,3,5])) (DG 3 1)))) (DL 1))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (DG 2 0)) (DL 1))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 4)) (DF 3) (DF 5) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DN (SW 218 0 2 0 0 [1,4])) (DG 3 1)) (BP 2 (DN (SW 415 1 2 0 0 [2,3,5])) (DG 3 1))) (DR 2))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (DL 2) (BP 2 (DN (SW 50 2 0 0 0 [2,4])) (DR 2))) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5) (DF 3))
]
private theorem sl98_ok : checkNarSlice certNarTbl 2964 sl98 = true := rfl

private def sl99 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 5 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 5 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 5 0)) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DN (SW 236 0 1 0 0 [0,3,4]))))) (BP 1 (BS 2 (DG 2 0) (DG 5 0)) (BS 2 (DG 2 0) (BP 2 (DG 5 1) (DG 5 1))))) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 5) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 309 0 1 0 0 [0,1,3])))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 4 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DR 3)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 218 1 2 0 0 [2,5]))) (DL 3)) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (DL 3)) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (DR 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 4) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 310 1 0 0 0 [3,4,0])) (DG 2 1))) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 230 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl99_ok : checkNarSlice certNarTbl 2969 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [5,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 230 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 45 2 0 0 0 [1,4])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2024 1 2 0 0 [4,5,1])) (DG 4 1)) (DG 4 0)) (BS 2 (BP 2 (DN (SW 313 0 1 0 0 [0,2,3])) (DG 4 1)) (DG 4 0))) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 308 0 1 0 0 [0,1,2]))))) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1))))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 4 0) (DG 5 0)) (DG 5 1)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 312 0 1 0 0 [0,3,4])) (DG 2 1)) (BP 2 (DG 5 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 3)) (DR 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 2973 sl100 = true := rfl

private def sl101 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 466 1 0 0 0 [4,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 5 0) (DN (SW 312 0 1 0 0 [0,2,3]))) (DL 4)) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 312 0 1 0 0 [0,2,3])) (DG 4 0)) (BP 2 (DG 5 0) (DG 4 0))) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)))) (DF 4) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 312 0 1 0 0 [0,2,3])) (DG 4 0)) (DG 4 1)) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 413 2 1 0 0 [4,3,2]))) (DL 4)) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl101_ok : checkNarSlice certNarTbl 2978 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 218 2 0 0 0 [5,2])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 415 1 2 0 0 [3,4,5])) (DG 4 1)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (SB (SW 45 2 0 0 0 [3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 310 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 3))) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 420 1 2 0 0 [3,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 420 1 2 0 0 [3,4,5])) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 415 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 415 1 2 0 0 [3,4,5])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 45 2 0 0 0 [3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 2983 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 420 1 2 0 0 [2,3,5])) (DG 3 1))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 420 1 2 0 0 [2,3,5])) (DG 3 1))) (DG 1 1))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 415 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 415 1 2 0 0 [2,3,5])) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DR 0)))) (DF 1) (SB (SW 45 2 0 0 0 [2,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2876 2 0 1 0 [4,5,0,1,3,2])) (DG 5 0)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 4) (DG 5 0)) (DG 4 1)) (DR 0)) (BP 0 (BS 2 (BP 2 (DR 4) (DG 4 0)) (DG 4 1)) (DR 0)))) (DF 5) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 53 1 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DN (SW 218 2 1 0 0 [5,3])) (DG 3 1)) (DG 3 0))) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))
]
private theorem sl103_ok : checkNarSlice certNarTbl 2987 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2185 1 2 0 0 [1,3,4,5])) (DG 5 0)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (DR 0)))) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2966 0 1 2 3 [0,1,2,3,4,5])) (DR 5)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 4) (DF 4) (DF 5) (DF 4) (DF 4) (DF 4) (DF 4) (DF 5)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 312 0 1 0 0 [0,1,2]))) (BP 2 (DG 3 1) (DG 5 0))) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DN (SW 313 0 1 0 0 [0,1,2]))) (DG 3 0))) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (BP 2 (DG 4 0) (DN (SW 313 0 1 0 0 [0,1,2]))) (DG 4 1))) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 5) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3))
]
private theorem sl104_ok : checkNarSlice certNarTbl 2992 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (BP 2 (DN (SW 413 1 2 0 0 [1,4,5])) (DG 3 0)) (DG 4 1))) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1))) (DG 1 1)))))) (DF 4) (SB (SW 153 1 0 0 0 [2,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 5) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 38 1 0 0 0 [0,2])) (DF 1)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 317 2 0 0 0 [4,5,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (SB (SW 12 2 0 0 0 [1,3])) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1))
]
private theorem sl105_ok : checkNarSlice certNarTbl 2997 sl105 = true := rfl

theorem nar_part5_ok : ∀ i, 2500 ≤ i → i < 3000 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 2744
  · 
    by_cases h1 : i < 2621
    · 
      by_cases h2 : i < 2571
      · 
        by_cases h3 : i < 2532
        · 
          by_cases h4 : i < 2514
          · 
            by_cases h5 : i < 2505
            · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 2505; omega)
            · 
              by_cases h6 : i < 2509
              · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 2509; omega)
              · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 2514; omega)
          · 
            by_cases h7 : i < 2519
            · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 2519; omega)
            · 
              by_cases h8 : i < 2525
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 2525; omega)
              · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 2532; omega)
        · 
          by_cases h9 : i < 2549
          · 
            by_cases h10 : i < 2537
            · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 2537; omega)
            · 
              by_cases h11 : i < 2543
              · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 2543; omega)
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 2549; omega)
          · 
            by_cases h12 : i < 2561
            · 
              by_cases h13 : i < 2556
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 2556; omega)
              · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 2561; omega)
            · 
              by_cases h14 : i < 2566
              · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 2566; omega)
              · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 2571; omega)
      · 
        by_cases h15 : i < 2596
        · 
          by_cases h16 : i < 2587
          · 
            by_cases h17 : i < 2576
            · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 2576; omega)
            · 
              by_cases h18 : i < 2582
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 2582; omega)
              · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 2587; omega)
          · 
            by_cases h19 : i < 2590
            · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 2590; omega)
            · 
              by_cases h20 : i < 2593
              · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 2593; omega)
              · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 2596; omega)
        · 
          by_cases h21 : i < 2607
          · 
            by_cases h22 : i < 2600
            · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 2600; omega)
            · 
              by_cases h23 : i < 2604
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 2604; omega)
              · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 2607; omega)
          · 
            by_cases h24 : i < 2616
            · 
              by_cases h25 : i < 2611
              · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 2611; omega)
              · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 2616; omega)
            · 
              by_cases h26 : i < 2619
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 2619; omega)
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 2621; omega)
    · 
      by_cases h27 : i < 2675
      · 
        by_cases h28 : i < 2647
        · 
          by_cases h29 : i < 2634
          · 
            by_cases h30 : i < 2625
            · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 2625; omega)
            · 
              by_cases h31 : i < 2629
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 2629; omega)
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 2634; omega)
          · 
            by_cases h32 : i < 2640
            · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 2640; omega)
            · 
              by_cases h33 : i < 2644
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 2644; omega)
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 2647; omega)
        · 
          by_cases h34 : i < 2658
          · 
            by_cases h35 : i < 2650
            · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 2650; omega)
            · 
              by_cases h36 : i < 2654
              · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 2654; omega)
              · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 2658; omega)
          · 
            by_cases h37 : i < 2666
            · 
              by_cases h38 : i < 2662
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 2662; omega)
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 2666; omega)
            · 
              by_cases h39 : i < 2670
              · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 2670; omega)
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 2675; omega)
      · 
        by_cases h40 : i < 2708
        · 
          by_cases h41 : i < 2689
          · 
            by_cases h42 : i < 2680
            · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 2680; omega)
            · 
              by_cases h43 : i < 2684
              · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 2684; omega)
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 2689; omega)
          · 
            by_cases h44 : i < 2699
            · 
              by_cases h45 : i < 2694
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 2694; omega)
              · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 2699; omega)
            · 
              by_cases h46 : i < 2704
              · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 2704; omega)
              · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 2708; omega)
        · 
          by_cases h47 : i < 2724
          · 
            by_cases h48 : i < 2714
            · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 2714; omega)
            · 
              by_cases h49 : i < 2720
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 2720; omega)
              · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 2724; omega)
          · 
            by_cases h50 : i < 2734
            · 
              by_cases h51 : i < 2729
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 2729; omega)
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 2734; omega)
            · 
              by_cases h52 : i < 2739
              · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 2739; omega)
              · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 2744; omega)
  · 
    by_cases h53 : i < 2868
    · 
      by_cases h54 : i < 2805
      · 
        by_cases h55 : i < 2776
        · 
          by_cases h56 : i < 2759
          · 
            by_cases h57 : i < 2749
            · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 2749; omega)
            · 
              by_cases h58 : i < 2754
              · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 2754; omega)
              · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 2759; omega)
          · 
            by_cases h59 : i < 2765
            · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 2765; omega)
            · 
              by_cases h60 : i < 2771
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 2771; omega)
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 2776; omega)
        · 
          by_cases h61 : i < 2790
          · 
            by_cases h62 : i < 2780
            · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 2780; omega)
            · 
              by_cases h63 : i < 2785
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 2785; omega)
              · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 2790; omega)
          · 
            by_cases h64 : i < 2798
            · 
              by_cases h65 : i < 2795
              · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 2795; omega)
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 2798; omega)
            · 
              by_cases h66 : i < 2801
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 2801; omega)
              · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 2805; omega)
      · 
        by_cases h67 : i < 2837
        · 
          by_cases h68 : i < 2821
          · 
            by_cases h69 : i < 2810
            · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 2810; omega)
            · 
              by_cases h70 : i < 2815
              · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 2815; omega)
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 2821; omega)
          · 
            by_cases h71 : i < 2826
            · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 2826; omega)
            · 
              by_cases h72 : i < 2831
              · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 2831; omega)
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 2837; omega)
        · 
          by_cases h73 : i < 2851
          · 
            by_cases h74 : i < 2841
            · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 2841; omega)
            · 
              by_cases h75 : i < 2846
              · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 2846; omega)
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 2851; omega)
          · 
            by_cases h76 : i < 2860
            · 
              by_cases h77 : i < 2855
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 2855; omega)
              · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 2860; omega)
            · 
              by_cases h78 : i < 2864
              · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 2864; omega)
              · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 2868; omega)
    · 
      by_cases h79 : i < 2933
      · 
        by_cases h80 : i < 2899
        · 
          by_cases h81 : i < 2882
          · 
            by_cases h82 : i < 2872
            · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 2872; omega)
            · 
              by_cases h83 : i < 2877
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 2877; omega)
              · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 2882; omega)
          · 
            by_cases h84 : i < 2887
            · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 2887; omega)
            · 
              by_cases h85 : i < 2893
              · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 2893; omega)
              · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 2899; omega)
        · 
          by_cases h86 : i < 2914
          · 
            by_cases h87 : i < 2904
            · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 2904; omega)
            · 
              by_cases h88 : i < 2909
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 2909; omega)
              · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 2914; omega)
          · 
            by_cases h89 : i < 2923
            · 
              by_cases h90 : i < 2919
              · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 2919; omega)
              · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 2923; omega)
            · 
              by_cases h91 : i < 2928
              · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 2928; omega)
              · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 2933; omega)
      · 
        by_cases h92 : i < 2969
        · 
          by_cases h93 : i < 2948
          · 
            by_cases h94 : i < 2938
            · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 2938; omega)
            · 
              by_cases h95 : i < 2943
              · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 2943; omega)
              · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 2948; omega)
          · 
            by_cases h96 : i < 2959
            · 
              by_cases h97 : i < 2954
              · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 2954; omega)
              · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 2959; omega)
            · 
              by_cases h98 : i < 2964
              · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 2964; omega)
              · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 2969; omega)
        · 
          by_cases h99 : i < 2983
          · 
            by_cases h100 : i < 2973
            · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 2973; omega)
            · 
              by_cases h101 : i < 2978
              · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 2978; omega)
              · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 2983; omega)
          · 
            by_cases h102 : i < 2992
            · 
              by_cases h103 : i < 2987
              · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 2987; omega)
              · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 2992; omega)
            · 
              by_cases h104 : i < 2997
              · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 2997; omega)
              · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 3000; omega)

end NarP05

end XYXAvoid
