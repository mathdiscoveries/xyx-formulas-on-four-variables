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
# Shared Narayana Library Verification Part 4 (states 2000..2499)
-/

@[expose] public section

namespace XYXAvoid

section NarP04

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
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 2 0)) (BP 2 (DG 1 1) (DG 2 0))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 1) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 2 0)) (BP 2 (DG 1 1) (DG 2 0))) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 1) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 2 (BP 2 (DR 1) (DG 2 0)) (BP 2 (DR 1) (DG 2 0))) (DG 0 0))))) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 428 1 2 0 0 [0,1,2])) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 2 1) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl0_ok : checkNarSlice certNarTbl 2000 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 310 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 1))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 1)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 470 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 310 1 2 0 0 [0,2,1])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 314 2 1 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl1_ok : checkNarSlice certNarTbl 2004 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (SB (SW 234 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 1) (DG 2 1))) (BP 1 (DG 0 1) (BS 2 (DG 2 1) (DG 2 1)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 386 1 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl2_ok : checkNarSlice certNarTbl 2009 sl2 = true := rfl

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 214 1 2 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 388 1 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 326 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (SB (SW 326 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl3_ok : checkNarSlice certNarTbl 2015 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 317 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 324 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 557 1 2 0 0 [0,0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 215 1 2 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (SB (SW 388 1 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))
]
private theorem sl4_ok : checkNarSlice certNarTbl 2020 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 324 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 324 1 2 0 0 [0,2,1])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0))
]
private theorem sl5_ok : checkNarSlice certNarTbl 2025 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 2 1)) (BP 2 (DG 1 1) (DG 2 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 2 1)) (BP 2 (DG 1 1) (DG 2 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 1 1) (DR 2)) (BP 2 (DG 1 1) (DR 2))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 236 2 1 0 0 [1,0,2])) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 405 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (SB (SW 234 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl6_ok : checkNarSlice certNarTbl 2029 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 1)))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 234 1 2 0 0 [0,2,1])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 0) (DG 2 0)) (DG 2 1)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 1 0) (DG 1 0)) (DG 2 1)) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 254 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1))
]
private theorem sl7_ok : checkNarSlice certNarTbl 2034 sl7 = true := rfl

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 311 2 1 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 1) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 1) (DG 1 0)) (BS 2 (DG 2 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 275 2 1 0 0 [1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl8_ok : checkNarSlice certNarTbl 2040 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (SB (SW 499 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 1) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (SB (SW 501 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 310 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 212 2 1 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 212 2 1 0 0 [1,2]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])))
]
private theorem sl9_ok : checkNarSlice certNarTbl 2046 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 265 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 265 1 2 0 0 [0,2,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 1) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (SB (SW 365 2 0 0 0 [1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 446 2 0 0 0 [1,2,0]))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 1) (DG 1 1))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 285 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (SB (SW 285 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl10_ok : checkNarSlice certNarTbl 2052 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl11_ok : checkNarSlice certNarTbl 2058 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (SB (SW 310 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 494 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 495 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (DG 1 0) (DG 1 0)))))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl12_ok : checkNarSlice certNarTbl 2064 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 495 0 2 0 0 [0,1,2])) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 234 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 1))))) (BP 0 (DR 0) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 410 2 1 0 0 [1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 2) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (TR (D (BS 0 (DL 2) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl13_ok : checkNarSlice certNarTbl 2069 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (SB (SW 444 0 1 0 0 [2,1,0])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (DL 2)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (SB (SW 234 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl14_ok : checkNarSlice certNarTbl 2075 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (SB (SW 494 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (SB (SW 495 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))))) (SB (SW 499 0 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 2) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 293 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (SB (SW 293 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl15_ok : checkNarSlice certNarTbl 2081 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 1) (DG 1 1))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 298 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (SB (SW 298 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 1) (DG 1 1))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 298 0 1 0 0 [1,0,2])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 293 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 294 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 293 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (SB (SW 294 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl16_ok : checkNarSlice certNarTbl 2087 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 293 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (DG 0 0) (DG 0 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 294 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 234 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))) (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DG 3 0)) (DG 2 0))) (BP 0 (DR 0) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 39 2 0 0 0 [1,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl17_ok : checkNarSlice certNarTbl 2093 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 2 1)) (BP 2 (DG 3 0) (DG 2 1))) (DR 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 1))) (BS 1 (BP 1 (BS 2 (DG 3 1) (BP 2 (DG 3 0) (DG 2 1))) (DR 1)) (BP 1 (BS 2 (DG 3 1) (BP 2 (DG 2 1) (DG 2 1))) (DR 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 2 1)) (BP 2 (DG 3 0) (DG 2 1))) (DR 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (BP 2 (DG 2 1) (DG 2 1))) (DR 1))) (BS 1 (BP 1 (BS 2 (DG 3 1) (BP 2 (DG 3 0) (DG 2 1))) (DR 1)) (BP 1 (BS 2 (DG 3 1) (BP 2 (DG 2 1) (DG 2 1))) (DR 1)))))) (DF 3) (DF 3) (DF 0) (DF 0) (DF 3) (DF 3) (DF 3) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 2) (DF 1) (DF 1) (SB (SW 557 2 0 0 0 [1,1,2,0])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (DL 3))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl18_ok : checkNarSlice certNarTbl 2100 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2044 0 1 2 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (BS 2 (DG 3 0) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 0) (DR 2)) (DL 2)) (BS 2 (DG 3 1) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 0) (DR 2)) (DL 2)) (BS 2 (DG 3 1) (DL 2))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 0) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 11 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,1])))
]
private theorem sl19_ok : checkNarSlice certNarTbl 2105 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4 1 0 0 0 [0,1]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 0) (DG 2 1)) (BP 2 (DG 3 0) (DG 2 1))) (DR 0)) (DL 0))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 1) (DL 2)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 1) (DG 2 1)) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1))
]
private theorem sl20_ok : checkNarSlice certNarTbl 2114 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 510 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (DG 1 0)) (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (DG 3 1))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 24 0 0 0 0 [3,1])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DG 3 0) (DG 2 1)))) (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DG 3 0) (DG 3 0)))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))) (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl21_ok : checkNarSlice certNarTbl 2124 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 3)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 3) (DF 2) (DF 2) (DF 3) (SB (SW 510 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 218 1 0 0 0 [3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 218 1 0 0 0 [3,1])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 3 0)) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 3 0)) (DG 2 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl22_ok : checkNarSlice certNarTbl 2132 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2051 0 1 2 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0)) (DG 2 1)) (BS 1 (DG 2 1) (DG 2 1))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 3) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 1) (DG 2 1)) (BS 1 (DL 1) (BP 1 (DG 2 0) (BS 2 (BP 2 (DG 3 1) (DN (SW 599 0 1 0 0 [0,1,1,2]))) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (DG 2 1) (DG 2 1)) (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (DG 2 1))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 1) (DG 2 1))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 259 0 1 0 0 [0,1,2])) (DR 3)) (DL 3)) (DR 2)) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl23_ok : checkNarSlice certNarTbl 2137 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (BP 1 (DG 1 1) (DG 2 0))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 2 0)))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (SB (SW 42 1 0 0 0 [0,1])) (DF 0) (DF 0) (DF 1) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 0) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (SB (SW 132 2 0 0 0 [1,1,2])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 323 1 2 0 0 [0,2,1])) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 8 1 0 0 0 [0,2])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 0) (DG 3 0)) (BP 2 (DG 2 0) (DG 3 0))) (BS 2 (DG 2 1) (BP 2 (DG 2 0) (DG 3 0)))) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 1 0) (DG 1 0)) (BP 2 (DG 1 0) (DG 2 0)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 0) (DG 3 0)) (DL 2)) (BS 2 (BP 2 (DG 2 0) (DG 3 0)) (DL 2))) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 1 0) (DG 2 0)) (DL 1))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3))
]
private theorem sl24_ok : checkNarSlice certNarTbl 2144 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 146 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 146 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 3) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 2 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 0) (SB (SW 8 1 0 0 0 [0,1])) (DF 1) (DF 3) (DF 0) (DF 0) (SB (SW 8 1 0 0 0 [0,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (DL 0))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 3) (SB (SW 510 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2))
]
private theorem sl25_ok : checkNarSlice certNarTbl 2151 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 510 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 2 (DG 2 0) (DG 2 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 1) (DF 1) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 2) (DG 3 1))) (BP 0 (DR 0) (BS 2 (DL 2) (DG 3 1))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 3)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 2) (DF 1)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 0) (DG 2 0)) (DG 2 1)) (DR 0)) (BP 0 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DG 2 0) (DG 1 0)) (BP 2 (DG 1 0) (DG 1 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 2) (DG 3 0)) (DG 2 1)) (DR 0)) (BP 0 (BS 2 (BP 2 (DR 2) (DG 2 0)) (DG 2 1)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (DR 1) (DG 2 0)) (BP 2 (DR 1) (DG 1 0))))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 285 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (DF 0))
]
private theorem sl26_ok : checkNarSlice certNarTbl 2158 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (DR 0)))) (SB (SW 156 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 0) (DG 3 0)) (BP 2 (DG 2 0) (DG 3 0))) (DR 0)) (DL 0))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 3 0)))) (BP 0 (DR 0) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1)))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (DL 0)))) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl27_ok : checkNarSlice certNarTbl 2165 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DN (SW 427 1 2 0 0 [1,2,3]))) (BP 2 (DG 3 0) (DG 3 0))) (BS 2 (DG 2 0) (BP 2 (DG 3 0) (DG 3 0)))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 247 2 0 0 0 [1,2,0]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 427 1 2 0 0 [1,2,3])) (DG 2 1)) (BP 2 (DG 3 0) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 3 0) (DG 2 1)))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 2) (DN (SW 432 2 1 0 0 [2,3,1]))) (DL 2)) (BS 2 (DG 3 1) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 1) (DG 2 0)) (DL 1))) (DL 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 432 1 2 0 0 [1,2,3]))) (DL 3)) (BS 2 (DG 2 0) (DL 3))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 2) (DF 2) (DF 3) (DF 3) (DF 3) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6 2 0 0 0 [2,1]))),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 432 1 2 0 0 [1,2,3])) (DG 2 1)) (DL 3)) (BS 2 (DG 2 0) (DL 3))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 3 0) (DG 2 0)) (DG 2 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DL 2) (DG 3 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl28_ok : checkNarSlice certNarTbl 2173 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 3) (BP 2 (DR 3) (DN (SW 339 0 1 0 0 [0,1,2])))) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 2) (BP 2 (DR 2) (DN (SW 42 1 0 0 0 [0,1])))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (DG 2 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 0) (BP 0 (DG 2 0) (DG 1 0)))))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (DL 0) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DN (SW 245 0 2 0 0 [0,2,3])) (DG 2 1))))) (BS 1 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 149 2 0 0 0 [1,1,2])) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (DL 0) (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (DG 1 0))))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0))
]
private theorem sl29_ok : checkNarSlice certNarTbl 2180 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 3 0) (DG 2 1)))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 3 0) (DG 2 1))))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 3 0) (DG 2 1)))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 53 2 0 0 0 [2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)) (BP 0 (DG 1 0) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 3 0) (DN (SW 432 0 1 0 0 [0,1,2]))) (BP 2 (DG 3 0) (DG 3 0)))) (DL 2))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 285 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2) (SB (SW 285 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 3) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 3) (DF 3) (DF 2) (DF 2) (SB (SW 653 1 0 0 0 [3,2,1,0])) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0))
]
private theorem sl30_ok : checkNarSlice certNarTbl 2188 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 42 2 0 0 0 [2,3])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 285 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2) (SB (SW 285 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 0 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (SB (SW 285 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2) (SB (SW 285 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 0 0) (DG 0 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 0)))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 328 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 3 0))) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 3 0))))))) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3)) (SB (SW 332 2 0 0 0 [3,2,1])) (DF 3) (DF 3) (DF 0) (DF 3) (DF 0) (DF 3) (DF 3)) (SB (SW 235 2 1 0 0 [1,0,3])) (DF 1) (DF 0) (DF 0) (SB (SW 311 2 1 0 0 [1,0,3])) (DF 1) (DF 1) (DF 0))
]
private theorem sl31_ok : checkNarSlice certNarTbl 2195 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 441 1 2 0 0 [0,2,3])) (DF 0) (SB (SW 496 1 2 0 0 [1,2,3])) (DF 0) (SB (SW 365 1 2 0 0 [0,2,3])) (DF 0) (DF 0) (SB (SW 418 1 2 0 0 [0,2,3]))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 440 1 2 0 0 [0,1,2])) (DF 0) (DF 2) (DF 0) (SB (SW 363 1 2 0 0 [0,1,2])) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)) (SB (SW 332 1 0 0 0 [3,2,0])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 214 2 1 0 0 [1,3])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 1) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 1) (DG 3 1)) (DG 0 1)) (BP 1 (BS 2 (DG 3 1) (DG 3 1)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 321 2 1 0 0 [1,3,2])) (DF 0) (DF 0) (SB (SW 388 2 1 0 0 [1,3,2])) (SB (SW 285 2 1 0 0 [1,3,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl32_ok : checkNarSlice certNarTbl 2201 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 2 1)) (BP 2 (DG 1 1) (DG 2 1))) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 2 1)) (BP 2 (DG 1 1) (DG 2 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 2 0) (BP 2 (DG 1 1) (DG 1 1)))) (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 2 0) (BP 2 (DG 1 1) (DG 1 1))))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 3) (DF 0) (DF 2) (DF 0)) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 233 2 1 0 0 [1,3,2])) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 434 0 1 0 0 [3,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 0) (DF 0) (SB (SW 418 1 2 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (SB (SW 252 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 252 0 2 0 0 [2,1,3])) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl33_ok : checkNarSlice certNarTbl 2205 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 276 2 0 0 0 [3,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 3 1)) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 256 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 3 0) (DG 1 1)) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 342 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1))
]
private theorem sl34_ok : checkNarSlice certNarTbl 2209 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (DG 1 0))))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 363 2 0 0 0 [2,3,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 435 1 2 0 0 [0,2,3])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,3,1])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 3 0))))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 234 1 2 0 0 [0,3,1])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))))) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 2 0))))))) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 357 1 2 0 0 [0,2,3])) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl35_ok : checkNarSlice certNarTbl 2213 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (SB (SW 655 0 1 0 0 [3,1,0,2])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 1) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 3 1) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0)) (SB (SW 296 0 1 0 0 [2,0,3])) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0)))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (SB (SW 296 0 1 0 0 [2,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 0 0) (BP 1 (DG 2 0) (DG 0 1)))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (SB (SW 390 1 2 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (BP 2 (DG 2 1) (DG 1 1)) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl36_ok : checkNarSlice certNarTbl 2218 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 285 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 1) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 1) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 3 1) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 262 1 0 0 0 [3,2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 262 1 0 0 0 [3,2,0]))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (SB (SW 285 2 1 0 0 [1,3,0])) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 1 1)) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (SB (SW 290 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0)) (SB (SW 328 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl37_ok : checkNarSlice certNarTbl 2223 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 2 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2009 0 1 2 0 [0,1,3])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2250 1 0 2 0 [2,3,0,1])) (DG 1 1))) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 1 1))) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 2215 0 1 2 0 [0,1,2,3])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2241 1 0 2 0 [2,3,0,1])) (DG 1 1))) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 234 1 2 0 0 [0,3,1])) (DR 1))) (DR 0))))) (DF 0) (SB (SW 691 2 1 0 0 [1,0,3,2])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 0 1))) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)))))) (DF 0) (DF 2) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (DG 3 0)) (DR 0))))) (DF 0) (SB (SW 444 1 2 0 0 [0,2,3])) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl38_ok : checkNarSlice certNarTbl 2227 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (BP 2 (DN (SW 2075 1 2 0 0 [3,2,0])) (DG 1 1))) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 1) (BP 2 (DN (SW 444 1 2 0 0 [0,2,3])) (DR 1))) (DR 0))))) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1))) (BS 1 (DG 0 0) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 1963 1 0 2 0 [2,1])) (DG 1 1))))) (BS 1 (DG 0 0) (DG 0 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 0) (DF 0) (SB (SW 446 1 2 0 0 [0,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 309 1 2 0 0 [0,2,1]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 1) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 1) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 309 2 1 0 0 [1,3,0])) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (DL 3)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl39_ok : checkNarSlice certNarTbl 2230 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 319 0 1 0 0 [2,0,3])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 285 0 1 0 0 [2,0,3])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 293 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 293 0 2 0 0 [2,1,3]))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 375 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 378 0 2 0 0 [2,1,3]))) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 1) (DG 2 1)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 1) (DG 2 1)) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DG 0 0) (BS 2 (DG 2 1) (DG 2 1))) (BP 0 (DG 0 0) (BS 2 (DG 2 1) (DG 2 1)))))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 330 0 1 0 0 [2,3,1])) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl40_ok : checkNarSlice certNarTbl 2235 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (BS 2 (DG 2 1) (DG 2 1))))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (DG 0 1) (DG 0 1)))))) (SB (SW 325 1 0 0 0 [3,1,0])) (DF 2) (DF 2) (SB (SW 325 1 0 0 0 [3,1,0])) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 234 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (DG 0 0) (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (SB (SW 357 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 656 0 1 0 0 [3,1,0,2])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 381 0 1 0 0 [3,0,2])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (SB (SW 381 0 1 0 0 [3,0,2])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl41_ok : checkNarSlice certNarTbl 2240 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 298 0 1 0 0 [2,0,3])) (DF 1) (DF 1) (SB (SW 298 0 1 0 0 [2,0,3])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 381 0 1 0 0 [3,0,2])) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 293 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 378 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 234 0 2 0 0 [2,1,3])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl42_ok : checkNarSlice certNarTbl 2246 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 1) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 1) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))))) (SB (SW 0 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (DL 4))) (DL 3))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (SB (SW 0 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 4 0)))) (BP 0 (DG 2 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))))))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0))
]
private theorem sl43_ok : checkNarSlice certNarTbl 2251 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 1) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 3 1))) (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 3 1)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 3 1))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (SB (SW 0 0 0 0 0 [0,2])) (DF 3) (DF 3) (DF 2) (DF 3) (DF 3) (DF 3) (DF 4)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 3 1))) (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 3 1)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 3 1))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 513 0 1 0 0 [0,2,1,3])) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 1) (DL 2)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 1) (DL 2)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (BS 2 (DG 4 1) (DG 3 0))) (DG 2 1))) (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 2 1))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (SB (SW 0 0 0 0 0 [0,1])) (DF 2) (DF 2) (DF 1) (DF 2) (DF 2) (DF 2) (DF 3))
]
private theorem sl44_ok : checkNarSlice certNarTbl 2255 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2293 1 0 2 0 [1,2,3,0,4])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 3 0)) (DG 2 0)) (DL 1))) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (DL 4) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DL 1)) (DR 4))))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (DG 2 0))) (BP 0 (DR 0) (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (DG 2 0))))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (SB (SW 4 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2013 0 2 1 0 [2,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 2007 0 2 1 0 [2,1,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 33 0 0 0 0 [0,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (BP 0 (DG 1 0) (DR 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2353 0 1 2 3 [0,1,2,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 266 2 1 0 0 [1,0,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl45_ok : checkNarSlice certNarTbl 2260 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 290 1 0 0 0 [1,2,0])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 2 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 83 0 0 0 0 [0,4,4])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 83 0 0 0 0 [0,1,1])) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2063 0 1 2 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2058 0 1 2 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 4 0) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (DG 3 0) (DG 1 0))))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 4) (DG 3 0)) (DG 1 0)) (BP 0 (DG 2 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (SB (SW 380 1 2 0 0 [0,2,1])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 309 1 2 0 0 [0,2,1])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 2 0 0 0 [3,4,0])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 322 2 0 0 0 [3,4,0])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl46_ok : checkNarSlice certNarTbl 2264 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 2 0 0 0 [3,4,0])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 322 2 0 0 0 [3,4,0])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 4 0) (DG 2 0)) (DG 3 0)))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2395 0 1 2 0 [0,1,2,3,4]))) (DG 2 0))))))) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 2360 0 1 2 0 [0,1,2,3,4]))) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0))
]
private theorem sl47_ok : checkNarSlice certNarTbl 2267 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 323 1 0 0 0 [1,2,0])) (DG 4 0)) (DG 3 0)) (DR 1)) (DL 1))) (BP 0 (BS 1 (DG 2 1) (DL 1)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 322 1 0 0 0 [1,2,0])) (DG 4 0)) (DG 3 0)) (DR 1)) (DL 1))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 2) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 2) (DF 0) (DF 0) (DF 1) (DF 1) (DF 2) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 4 1))) (BP 1 (DG 1 1) (BS 2 (DG 4 1) (DG 4 1)))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 4 1))))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1)) (DF 3) (DF 1) (DF 0) (DF 0) (DF 3) (DF 1) (DF 1) (DF 0)) (DF 2) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 4 0)) (BP 2 (DG 3 0) (DG 4 0))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 4 0)) (BP 2 (DG 3 0) (DG 4 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 1) (BP 2 (DG 3 0) (DG 4 0))) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (BP 2 (DG 3 0) (DG 3 0))) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (BP 2 (DG 3 0) (DG 3 0))) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 1) (BP 2 (DG 3 0) (DG 3 0))) (DG 1 1)))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 0) (DF 0) (DF 3) (DF 1) (DF 3) (DF 0)) (DF 2) (DF 3) (DF 3) (DF 2) (DF 3) (DF 2) (DF 3) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 1) (DF 0) (DF 0) (DF 1) (DF 2) (DF 1) (DF 0))
]
private theorem sl48_ok : checkNarSlice certNarTbl 2272 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (BS 2 (BP 2 (DG 3 0) (DG 4 0)) (DG 3 1))) (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (BS 2 (BP 2 (DG 3 0) (DG 3 0)) (DG 3 1))))) (DF 1) (DF 1) (DF 0) (DF 0) (DF 3) (DF 1) (DF 1) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (BP 2 (DG 4 0) (DG 3 1))) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))))) (BS 1 (BP 1 (BS 2 (DG 4 1) (BP 2 (DG 4 0) (DG 3 1))) (DG 2 0)) (BP 1 (BS 2 (DG 4 1) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (BP 2 (DG 4 0) (DG 3 1))) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))))) (BS 1 (BP 1 (BS 2 (DG 4 1) (BP 2 (DG 4 0) (DG 3 1))) (DG 2 0)) (BP 1 (BS 2 (DG 4 1) (BP 2 (DG 3 1) (DG 3 1))) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1)))))))) (DF 4) (DF 4) (DF 0) (DF 0) (DF 4) (DF 4) (DF 4) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 3) (DF 2) (DF 1) (DF 2) (DF 1) (DF 3) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 3 1) (DL 2)) (DG 1 0)) (DL 0))) (SB (SW 8 0 0 0 0 [2,1])) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 244 0 2 0 0 [0,2,4])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl49_ok : checkNarSlice certNarTbl 2277 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 568 0 1 0 0 [0,4,1,3])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 6 1 0 0 0 [3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 19 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (SB (SW 492 0 1 0 0 [2,1,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 19 1 0 0 0 [2,0]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 6 1 0 0 0 [3,4])) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 244 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 283 2 0 0 0 [3,4,0])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 2283 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2205 0 2 1 0 [2,1,4,3])) (DN (SW 2029 0 2 1 0 [2,1,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 249 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 249 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 7 2 0 0 0 [2,3])) (DR 2)) (DL 2)) (BS 2 (BP 2 (DN (SW 7 2 0 0 0 [2,3])) (DR 2)) (DL 2))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 406 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 406 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 404 2 1 0 0 [3,4,2]))) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 404 2 1 0 0 [3,4,2]))) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl51_ok : checkNarSlice certNarTbl 2289 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 1) (DG 4 1))) (DG 1 0))) (DL 0))) (SB (SW 491 2 0 0 0 [3,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 218 1 2 0 0 [2,4]))) (DL 3)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 241 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2051 0 1 2 0 [1,2,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DL 3) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2270 0 1 2 3 [0,1,2,3,4])) (DG 2 1)) (DL 4)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 243 0 2 0 0 [0,2,4])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl52_ok : checkNarSlice certNarTbl 2294 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 224 0 1 0 0 [0,1,2])) (DG 3 1)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 593 1 2 0 0 [0,1,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DR 2)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (SB (SW 684 1 2 0 0 [0,1,2,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 11 0 0 0 0 [0,2])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))) (DL 0))) (SB (SW 6 0 0 0 0 [0,4])) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 2300 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 6 0 0 0 0 [0,2])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 555 0 1 0 0 [2,0,1,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 227 0 1 0 0 [0,1,2]))) (DL 4)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (DG 4 0) (BP 2 (DN (SW 525 0 1 0 0 [0,1,2,3])) (DG 4 1))) (DR 2))) (DR 0)) (DL 0))) (DF 4) (SB (SW 55 1 0 0 0 [2,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 104 0 0 0 0 [0,2,1])) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 232 0 2 0 0 [0,2,4])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 285 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2))
]
private theorem sl54_ok : checkNarSlice certNarTbl 2307 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2044 0 1 2 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 41 1 0 0 0 [2,0])) (DR 1)) (DL 1)) (DR 2)) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 285 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 231 0 2 0 0 [0,2,4]))) (BP 2 (DG 2 1) (DG 4 0))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 38 2 0 0 0 [1,3]))) (BP 2 (DR 1) (DG 3 0))) (DR 0)) (DL 2)))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2]))),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 4 0)) (BP 1 (DG 2 1) (DG 4 0))) (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 4 0)))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 42 1 0 0 0 [0,2])))
]
private theorem sl55_ok : checkNarSlice certNarTbl 2314 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 452 0 1 0 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1979 1 2 0 0 [3,4,2])) (DG 2 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0))) (BP 1 (DG 3 0) (DG 3 0))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 3 0)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2056 0 1 2 0 [1,3,4])) (DG 3 0)) (DL 2)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 3) (DF 0) (DF 0) (DF 1)) (DF 3) (DF 2) (DF 3) (DF 2) (SB (SW 349 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 2 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 17 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 3 0) (DG 1 1)))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 20 2 0 0 0 [3,1])) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 3) (DG 4 0)) (DL 3)) (BS 2 (DG 4 1) (DL 3))) (DL 0))) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 0)) (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 2319 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 0)) (BP 0 (BS 2 (DG 3 0) (DG 3 0)) (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (DG 2 0) (DG 2 0)) (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (DG 2 0))) (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 1) (DF 0) (DF 2) (DF 0) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 1) (DF 0) (SB (SW 545 1 2 0 0 [0,1,2,3])) (DF 0) (DF 1) (DF 1)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 0)) (DG 2 1))) (BP 0 (BS 1 (DG 2 1) (DG 2 1)) (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (DG 2 1))))) (DF 0) (DF 2) (DF 2) (DF 0) (DF 2) (DF 0) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 617 0 1 0 0 [0,1,4,2])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 1) (DF 3) (DF 2) (DF 2) (DF 2))
]
private theorem sl57_ok : checkNarSlice certNarTbl 2326 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))) (BP 0 (DR 0) (BS 2 (DG 2 0) (DG 2 0))))) (SB (SW 40 0 0 0 0 [0,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DR 3)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 503 0 1 0 0 [1,2,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 961 0 1 0 0 [0,1,3,2,4])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 1 (DG 2 0) (DG 2 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 24 0 0 0 0 [4,1])) (DF 4) (DF 4) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (DG 1 0)) (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (BS 2 (BP 2 (DG 3 0) (DG 4 0)) (DG 3 1))))) (DF 4) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (DG 1 0)) (BP 0 (BS 2 (DG 3 1) (DG 3 1)) (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (DG 3 1))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 2) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 4 0)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl58_ok : checkNarSlice certNarTbl 2332 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))) (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)) (BS 2 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 4)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (SB (SW 510 0 1 0 0 [2,1,3])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (DG 2 0)) (DL 4)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 2) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 602 0 1 0 0 [0,1,2,3]))) (DL 4)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 273 0 1 0 0 [0,1,3]))) (DL 4)) (DG 1 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl59_ok : checkNarSlice certNarTbl 2339 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 339 1 2 0 0 [2,3,4])) (DG 3 1)))) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 2) (BP 2 (DN (SW 42 2 0 0 0 [2,3])) (DR 2))) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2111 2 0 1 0 [2,3,4,1])) (DR 2)) (DL 2)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 11 2 0 0 0 [2,4])) (DR 2)) (DL 2)) (DG 1 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1996 2 0 1 0 [4,3,2])) (DG 3 1)) (DG 3 0)) (DR 1)) (DG 2 1)) (BS 1 (DG 2 1) (DG 2 1))) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 259 2 0 0 0 [2,3,1])) (DR 2)) (DL 2)) (DR 1)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 258 1 2 0 0 [1,3,4])) (DR 3)) (DL 3)) (DG 2 0)) (DL 1)) (BS 1 (DG 2 1) (DL 1))) (DL 0))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 396 1 2 0 0 [1,2,3])) (DG 4 0)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 4 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1))
]
private theorem sl60_ok : checkNarSlice certNarTbl 2344 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 3 1) (DN (SW 397 1 2 0 0 [1,2,3]))) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0)))) (BS 1 (DL 1) (BP 1 (BS 2 (DG 4 1) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))))) (DL 0))) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (DN (SW 174 1 0 0 0 [1,2,3])) (DG 3 0))) (DR 4)) (DL 0)))) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (SB (SW 687 1 2 0 0 [0,2,1,3])) (DF 0) (DF 0) (SB (SW 49 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 2 (DG 3 1) (DG 3 1))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 2 0)) (BS 2 (BP 2 (DN (SW 250 0 2 0 0 [0,2,3])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (SB (SW 12 2 0 0 0 [1,2])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 266 2 1 0 0 [1,0,3])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (DG 1 0))) (DL 0))) (SB (SW 661 1 2 0 0 [0,1,2,3])) (DF 0) (DF 0) (SB (SW 661 1 2 0 0 [0,1,2,3])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1))
]
private theorem sl61_ok : checkNarSlice certNarTbl 2349 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (DL 3) (DG 4 1)) (BS 2 (DL 3) (BP 2 (DR 3) (DG 4 0)))) (BP 1 (BS 2 (DL 3) (DG 4 1)) (BS 2 (DL 3) (BP 2 (DR 3) (DG 4 0)))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 33 0 0 0 0 [0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (DG 3 0)) (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (BS 2 (BP 2 (DN (SW 2110 0 1 2 0 [0,1,2,4])) (DG 2 1)) (DG 4 0)))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 3) (DF 1) (DF 4) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (DG 4 0) (DG 4 0)) (BS 2 (BP 2 (DN (SW 2110 0 1 2 0 [0,1,2,4])) (DG 2 1)) (DG 4 0)))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 3 0)) (BP 1 (BS 2 (BP 2 (DN (SW 2194 1 2 0 0 [3,4,1,2])) (DG 2 1)) (DG 4 0)) (BS 2 (DG 4 0) (DG 4 0)))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 4 0) (DN (SW 2308 0 1 2 0 [0,1,2,3,4]))) (DL 2)) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (DL 2)) (DG 1 1))) (DR 0)) (DL 0))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 600 0 1 0 0 [2,0,1,3]))),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 259 0 1 0 0 [0,1,3])) (DR 4)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl62_ok : checkNarSlice certNarTbl 2355 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 259 0 1 0 0 [0,1,3])) (DR 4)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2108 0 1 2 0 [0,1,2,4])) (DG 4 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 259 0 1 0 0 [0,1,2])) (DR 3)) (DG 4 1)) (DR 2)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2109 0 1 2 0 [0,1,2,3])) (DR 4)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 285 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 26 2 0 0 0 [1,3])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 285 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 26 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl63_ok : checkNarSlice certNarTbl 2361 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 4 0) (BP 2 (DG 2 1) (DG 4 1)))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (DG 3 0) (BP 2 (DR 1) (DG 3 1)))) (BP 1 (DR 0) (DG 2 0))))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2284 1 0 2 0 [1,2,3,0,4])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DL 1)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 26 0 0 0 0 [0,4])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 259 1 0 0 0 [1,2,0])) (DG 4 0)) (DL 3)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 479 0 1 0 0 [1,2,4])) (DG 3 1)) (DG 3 0)) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 479 0 1 0 0 [1,2,4])) (DG 4 0)) (DG 2 0)) (DG 1 0)) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 1 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (DG 2 0) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (SB (SW 640 0 1 0 0 [3,1,2,4])) (DF 3) (DF 3) (SB (SW 349 0 1 0 0 [3,2,4])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 0) (DF 0) (DF 2) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl64_ok : checkNarSlice certNarTbl 2367 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 4 0)) (DG 2 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (SB (SW 30 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 1) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 1) (BP 2 (DN (SW 1967 2 0 1 0 [2,3,1])) (DR 2)))) (DG 1 0))) (DL 0))) (DF 2) (TR (D (BS 0 (DL 2) (DL 0)))) (DF 2) (DF 2) (TR (D (BS 0 (DL 2) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 3) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 4 1) (DG 4 1)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 4 1) (DG 4 1)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 4 1) (DG 4 1)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 0) (DF 1) (DF 2) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 1) (DF 1) (SB (SW 310 0 2 0 0 [3,2,4])) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 0) (DF 1) (DF 1) (DF 1) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 284 0 2 0 0 [0,2,4]))) (DG 2 0)) (DG 1 1)) (DL 3)) (BS 1 (DG 1 0) (DL 3))) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl65_ok : checkNarSlice certNarTbl 2373 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2223 0 1 2 0 [1,2,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2236 1 2 0 0 [4,3,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2192 1 2 0 0 [3,4,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2164 0 1 2 0 [0,1,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 3 0) (DG 4 0)) (DG 3 1)) (BS 2 (BP 2 (DG 3 0) (DG 4 0)) (DG 3 1))) (DL 0))) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 0) (DG 4 0)) (DL 2)) (BS 2 (BP 2 (DG 2 0) (DG 4 0)) (DL 2))) (DL 0))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2236 1 2 0 0 [4,3,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (DG 2 1) (DG 4 0)) (DG 2 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 36 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2128 0 1 2 0 [0,1,2,4])) (DG 4 0)) (DG 2 0)) (DR 3)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))
]
private theorem sl66_ok : checkNarSlice certNarTbl 2380 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 278 0 1 0 0 [0,1,3])) (DR 4)) (DG 2 0)) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2056 1 2 0 0 [4,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 349 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (DG 2 1) (DG 2 1)) (BS 2 (BP 2 (DG 4 0) (DG 4 0)) (DG 2 1))) (DL 1))) (SB (SW 62 2 0 0 0 [3,1])) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DN (SW 313 0 2 0 0 [0,3,4]))) (DG 2 0))) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0)))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DN (SW 211 0 1 0 0 [0,1]))))) (BP 1 (DG 1 1) (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 312 0 1 0 0 [0,2,3])) (DR 4)) (DL 4)) (DG 1 1)) (DL 2)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DL 2)) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl67_ok : checkNarSlice certNarTbl 2387 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 140 0 0 0 0 [4,0,4])) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 310 0 1 0 0 [0,1,3])))) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DR 3))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 230 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 420 1 2 0 0 [2,3,4])) (DG 3 1))) (DR 2))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DN (SW 2161 0 1 2 0 [0,1,3,4])))))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 3) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DG 2 1) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DR 0)))) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (SB (SW 22 1 0 0 0 [0,2])) (DF 0) (DF 0) (DF 0))
]
private theorem sl68_ok : checkNarSlice certNarTbl 2393 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2024 2 0 1 0 [4,1,2])) (DN (SW 313 0 2 0 0 [0,3,4]))) (DL 3)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 312 0 2 0 0 [0,3,4])) (DG 2 1)) (DL 3)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2160 0 1 2 0 [0,1,2,3])) (DN (SW 313 0 2 0 0 [0,2,3]))) (DL 2)) (DG 1 1)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 1) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2170 1 0 2 0 [1,2,3,4])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 354 1 2 0 0 [1,3,4])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl69_ok : checkNarSlice certNarTbl 2399 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 415 1 2 0 0 [1,2,4])) (DG 2 1)) (DG 2 0)) (DR 1))) (DR 0)) (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 3 0) (DG 2 1)) (DG 2 0)) (DR 1))) (DR 0)))) (DF 0) (DF 3) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 45 2 0 0 0 [1,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 4 1) (DG 4 1)) (DG 4 0)) (DG 2 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (DR 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 2 0)) (BP 1 (DG 4 0) (DG 2 0))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (DG 2 0) (DG 2 0))) (DR 0))))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 312 0 1 0 0 [0,1,2])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (DG 2 0))))) (BP 0 (BS 1 (DG 1 0) (DG 1 0)) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 1) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DR 1)) (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DR 1))) (BS 1 (DG 2 1) (BP 1 (BS 2 (BP 2 (DN (SW 323 2 0 0 0 [3,4,0])) (DR 3)) (DG 4 1)) (DR 1)))) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DR 1)) (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (DR 1))) (BS 1 (DG 2 1) (BP 1 (BS 2 (BP 2 (DN (SW 322 2 0 0 0 [3,4,0])) (DR 3)) (DG 4 1)) (DR 1)))))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 2) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 0) (DF 4) (DF 0) (DF 4) (DF 2))
]
private theorem sl70_ok : checkNarSlice certNarTbl 2404 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 2 0) (DG 1 1)))) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (SB (SW 247 1 2 0 0 [0,1,2])) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (DG 2 0) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 54 2 0 0 0 [3,4])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 3 0)) (DG 2 0)) (DR 0)))) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 1 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 3 0)) (DL 2)) (DR 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 2) (DF 2) (DF 3) (DF 4) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 3 0)) (BP 1 (DG 1 1) (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 2 1))))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 2) (SB (SW 39 1 0 0 0 [4,3])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 1)) (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 3) (DF 2) (DF 2) (SB (SW 26 0 0 0 0 [4,0])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 2 1) (DG 2 1))) (DG 1 1))) (DR 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0))
]
private theorem sl71_ok : checkNarSlice certNarTbl 2409 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,4]))) (BP 2 (DG 2 1) (DG 4 0))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 327 0 2 0 0 [0,2,4]))) (BP 2 (DG 2 1) (DG 4 0))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,4])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 329 0 2 0 0 [0,2,4])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2398 0 1 2 0 [0,1,2,3,4])) (DG 2 1)) (DG 4 0)) (DR 3)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 4 0))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 327 0 1 0 0 [0,1,3]))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl72_ok : checkNarSlice certNarTbl 2416 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 327 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 4 1))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (DN (SW 38 1 0 0 0 [4,3]))) (BP 1 (DG 1 1) (DG 3 0))) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 321 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 3 0)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 321 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 326 0 1 0 0 [0,1,3])) (DG 2 1)) (DL 4)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 326 0 1 0 0 [0,1,2])) (DG 3 0)) (BP 2 (DG 4 0) (DG 3 0))) (DG 1 1)) (DL 2)) (DR 0)) (DL 0))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 1 2 0 0 [1,3,4])) (DG 3 1)) (BP 2 (DG 4 0) (DG 3 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl73_ok : checkNarSlice certNarTbl 2422 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2252 0 1 2 0 [0,1,2,3,4])) (DN (SW 2254 0 1 2 0 [0,1,2,3,4]))) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 270 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 270 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DL 3)) (DR 0)) (DL 0))) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 273 0 1 0 0 [0,1,3]))) (DL 4)) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2056 1 2 0 0 [4,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 0) (DG 3 1)) (DG 3 0))) (DG 1 0)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl74_ok : checkNarSlice certNarTbl 2428 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 270 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 2) (DN (SW 2313 0 1 2 0 [0,1,2,3,4]))) (DL 2)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 2) (BP 2 (DR 2) (DN (SW 2313 0 1 2 0 [0,1,2,3,4])))) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1))) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (DL 4) (BP 1 (DN (SW 42 1 0 0 0 [4,3])) (DG 1 1))) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl75_ok : checkNarSlice certNarTbl 2434 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 251 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DN (SW 42 1 0 0 0 [4,3])) (DG 1 1)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2326 0 1 2 0 [0,1,2,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DN (SW 2328 0 1 2 0 [0,1,2,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 1 (BP 1 (DG 3 0) (BS 2 (DG 2 0) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1) (DF 1) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2328 0 1 2 0 [0,1,2,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2329 0 1 2 0 [0,1,2,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl76_ok : checkNarSlice certNarTbl 2439 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 0 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 1) (DG 2 1)) (BP 1 (DG 2 1) (DG 2 1))) (DR 0)))) (DF 2) (SB (SW 162 0 0 0 0 [0,1,2])) (DF 2) (DF 2) (SB (SW 471 0 2 0 0 [2,3,4])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)),
  (FR 0 (FR 2 (D (BS 0 (BP 0 (DG 1 0) (DR 0)) (BP 0 (BS 2 (DG 3 0) (BP 2 (DG 3 1) (DG 3 1))) (DR 0)))) (DF 3) (SB (SW 471 0 1 0 0 [3,2,4])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 1 1))) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 2 0)) (BP 1 (BS 2 (BP 2 (DG 3 1) (DG 3 1)) (DG 3 0)) (DG 2 0))) (DR 0)))) (SB (SW 12 0 0 0 0 [4,0])) (DF 3) (DF 3) (SB (SW 12 0 0 0 0 [4,0])) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 4) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 3) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 387 2 1 0 0 [3,4,2])) (DR 3))) (DG 2 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 387 2 1 0 0 [3,4,2])) (DR 3)) (DL 3)) (DG 2 0)) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 395 2 1 0 0 [4,3,2])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 0)))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0)) (SB (SW 12 2 0 0 0 [2,3])) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl77_ok : checkNarSlice certNarTbl 2444 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 354 1 2 0 0 [1,3,4])) (DG 3 1)) (DG 3 0)) (DR 1)) (DL 1)) (DR 0)) (BP 0 (BS 1 (BP 1 (DG 2 0) (DR 1)) (DL 1)) (DR 0)))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 2 1 0 0 [3,4,2])) (DR 3)) (DL 3)) (DG 1 1)) (DG 1 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 392 2 1 0 0 [3,4,2])) (DR 3)) (DL 3)) (DG 1 1)) (BP 1 (DG 2 0) (DG 1 1)))) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 4) (DF 1) (DF 2) (DF 1) (DF 2) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 4) (DN (SW 432 1 2 0 0 [2,3,4]))) (DL 4)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 4) (DF 4) (DF 3) (DF 3) (DF 4) (DF 4) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 432 1 2 0 0 [2,3,4])) (DG 3 1)) (DL 4)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 2) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 432 1 2 0 0 [2,3,4])) (DG 3 1)) (DL 4)) (DG 1 1)) (DL 2)) (BS 1 (DG 1 0) (DL 2))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 341 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 1 (DG 1 0) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl78_ok : checkNarSlice certNarTbl 2450 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DG 3 0) (DR 1)))) (BP 0 (DR 0) (BS 1 (DG 2 1) (BP 1 (DG 3 0) (DR 1)))))) (TR (D (BS 1 (BP 1 (DG 1 0) (DR 0)) (BP 1 (DG 2 0) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 2 0) (BP 1 (BS 2 (BP 2 (DN (SW 700 0 1 0 0 [0,1,2,3])) (DG 4 1)) (DG 4 0)) (DG 2 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 2) (SB (SW 22 0 0 0 0 [3,0])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (BP 1 (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 703 0 1 0 0 [0,1,2,3])))) (DR 2)))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 91 0 0 0 0 [2,0,1])) (DF 2)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DN (SW 338 0 2 0 0 [0,2,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 454 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0)) (BS 2 (DG 3 0) (DG 3 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 1) (DF 3) (DF 1) (DF 2) (DF 1) (DF 1) (DF 3)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 2) (DG 1 0))) (DL 0))) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl79_ok : checkNarSlice certNarTbl 2456 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 369 2 1 0 0 [4,3,2])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 464 1 2 0 0 [2,3,4])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 3 0) (DN (SW 416 1 2 0 0 [1,2,4]))) (DG 2 0)) (DR 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 636 2 0 0 0 [1,3,2,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)),
  (FR 2 (FR 1 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 231 1 2 0 0 [1,2,4]))) (DG 3 1)) (DR 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 247 2 0 0 0 [1,3,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 3) (DF 2) (DF 2) (DF 3) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 2 1 0 0 [3,4,2])) (DN (SW 410 2 1 0 0 [3,4,1]))) (DL 3)) (DG 2 0)) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 3 0) (BP 2 (DN (SW 700 1 2 0 0 [1,2,3,4])) (DG 3 1))) (BS 2 (DG 3 0) (DG 3 0))) (DL 1))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (SB (SW 30 1 0 0 0 [4,1])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3))
]
private theorem sl80_ok : checkNarSlice certNarTbl 2462 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 4) (BP 2 (DR 4) (DN (SW 345 0 1 0 0 [0,1,2])))) (DG 1 1)))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 3) (BS 2 (BP 2 (DR 4) (DN (SW 2425 0 1 2 0 [0,1,2,3,4]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DG 4 0) (DN (SW 2426 0 1 2 0 [0,1,2,3,4]))) (DL 3))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 4) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 2) (BS 2 (BP 2 (DN (SW 2168 0 1 2 0 [0,1,3,4])) (DG 3 0)) (DL 3))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 1 1) (BS 2 (BP 2 (DN (SW 2416 0 1 2 0 [0,1,2,3,4])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (BP 2 (DN (SW 339 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1)))) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (SB (SW 687 1 2 0 0 [0,2,1,3])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl81_ok : checkNarSlice certNarTbl 2468 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 339 0 1 0 0 [0,1,3]))) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 42 1 0 0 0 [4,3])) (DG 1 1)))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DR 1) (DN (SW 42 1 0 0 0 [0,2]))) (DL 1)) (DR 0)))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 339 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (SB (SW 686 1 2 0 0 [0,2,3,1])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DN (SW 339 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (BP 2 (DN (SW 42 1 0 0 0 [0,2])) (DR 1)) (DL 1)) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (BP 2 (DG 4 1) (DN (SW 339 0 1 0 0 [0,1,3]))) (DG 4 0)) (DG 1 1)))) (DL 0))) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DN (SW 174 1 0 0 0 [2,3,4])) (DG 1 1)))) (DL 0)))) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (SB (SW 71 1 0 0 0 [1,0,2])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl82_ok : checkNarSlice certNarTbl 2474 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 339 0 1 0 0 [0,1,2])) (DG 4 0))) (DG 1 1)))) (DL 0))) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (DL 0) (BP 1 (BS 2 (DL 2) (BP 2 (DN (SW 42 1 0 0 0 [0,1])) (DG 3 0))) (DR 0))))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (BS 2 (DG 2 0) (DG 2 0)) (DG 1 1)))) (BP 0 (DR 0) (BS 1 (DG 1 0) (BP 1 (DG 1 1) (DG 1 1)))))) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 3) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (BS 2 (BP 2 (DN (SW 428 1 2 0 0 [1,3,4])) (DG 3 1)) (DG 3 0))) (DL 1))) (BP 0 (DR 0) (BS 1 (BP 1 (DR 1) (DG 2 0)) (DL 1))))) (DF 2) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 449 1 2 0 0 [2,3,4])) (DG 3 1)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 3) (DF 4) (DF 3) (DF 3) (DF 4) (DF 3) (DF 4) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 559 1 2 0 0 [1,1,2,4]))) (DG 3 1)) (DR 1)))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 2 (BP 2 (DR 1) (DN (SW 46 2 0 0 0 [1,3]))) (DG 2 1))) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl83_ok : checkNarSlice certNarTbl 2478 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DG 4 1)))) (BP 1 (DG 2 1) (BS 2 (DG 4 0) (BP 2 (DG 4 1) (DN (SW 954 0 1 0 0 [0,0,1,2,3])))))) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 365 0 1 0 0 [0,1,3])) (DG 2 1)) (BP 2 (DG 4 0) (DG 2 1))) (DG 1 1)) (BP 1 (DG 3 0) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2197 1 2 0 0 [3,4,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 219 1 0 0 0 [3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 219 1 0 0 0 [3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 361 0 1 0 0 [0,1,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl84_ok : checkNarSlice certNarTbl 2483 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 3 0) (DG 1 1)) (BP 1 (BS 2 (BP 2 (DG 4 0) (DG 2 1)) (BP 2 (DN (SW 362 0 1 0 0 [0,1,3])) (DG 2 1))) (DG 1 1))) (DR 0)) (DL 0))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (BS 2 (DL 4) (BP 2 (DG 3 1) (DN (SW 362 0 1 0 0 [0,1,2])))) (DG 1 1))) (DR 0)) (DL 0))) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 2 0) (DG 1 1)) (BP 1 (BS 2 (DL 3) (BP 2 (DN (SW 362 0 1 0 0 [0,1,2])) (DG 4 0))) (DG 1 1))) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3)) (DF 1) (DF 2) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DN (SW 2464 0 1 2 0 [0,1,2,3,4])) (DG 3 0)) (DG 3 1)) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 636 2 0 0 0 [1,3,2,0])) (DG 2 0)) (DG 2 1)) (DR 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 3) (DF 2) (DF 2) (DF 4) (DF 2) (DF 3) (DF 2)),
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 559 1 2 0 0 [1,1,2,4]))) (DG 3 1)) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 1) (DN (SW 46 2 0 0 0 [1,3]))) (DG 2 1)) (DR 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl85_ok : checkNarSlice certNarTbl 2489 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DL 1) (BP 1 (BS 2 (DG 2 0) (BP 2 (DG 4 0) (DG 3 0))) (DR 1))) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 2 (DL 1) (BP 2 (DG 3 0) (DG 2 0))) (DR 0)) (DL 0)))) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 3) (DF 2)),
  (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 366 0 1 0 0 [0,1,2])) (DG 4 0)) (DG 3 0)) (DG 2 0)) (DL 1)) (DR 0)) (DL 0))) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 404 1 2 0 0 [1,3,4])) (DG 3 1)) (DG 3 0)) (DG 2 0)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 4) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DR 3) (DN (SW 2466 0 1 2 0 [0,1,2,3,4]))) (DL 3)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DR 1) (BS 2 (DG 3 0) (BP 2 (DN (SW 2467 0 1 2 0 [0,1,2,3,4])) (DG 3 1)))) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 2 1 0 0 0 [4,1])) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (D (BS 0 (DL 0) (BP 0 (BS 1 (BP 1 (BS 2 (DG 4 1) (DG 4 1)) (BS 2 (BP 2 (DG 4 0) (DN (SW 412 1 0 0 0 [3,0,1]))) (DG 4 1))) (DL 3)) (DR 0)))) (DF 2) (DF 4) (DF 2) (DF 2) (DF 4) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 3) (DF 1)) (DF 0) (SB (SW 17 1 0 0 0 [2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl86_ok : checkNarSlice certNarTbl 2494 sl86 = true := rfl

theorem nar_part4_ok : ∀ i, 2000 ≤ i → i < 2500 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 2251
  · 
    by_cases h1 : i < 2124
    · 
      by_cases h2 : i < 2052
      · 
        by_cases h3 : i < 2025
        · 
          by_cases h4 : i < 2009
          · 
            by_cases h5 : i < 2004
            · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 2004; omega)
            · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 2009; omega)
          · 
            by_cases h6 : i < 2015
            · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 2015; omega)
            · 
              by_cases h7 : i < 2020
              · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 2020; omega)
              · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 2025; omega)
        · 
          by_cases h8 : i < 2034
          · 
            by_cases h9 : i < 2029
            · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 2029; omega)
            · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 2034; omega)
          · 
            by_cases h10 : i < 2040
            · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 2040; omega)
            · 
              by_cases h11 : i < 2046
              · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 2046; omega)
              · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 2052; omega)
      · 
        by_cases h12 : i < 2081
        · 
          by_cases h13 : i < 2064
          · 
            by_cases h14 : i < 2058
            · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 2058; omega)
            · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 2064; omega)
          · 
            by_cases h15 : i < 2069
            · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 2069; omega)
            · 
              by_cases h16 : i < 2075
              · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 2075; omega)
              · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 2081; omega)
        · 
          by_cases h17 : i < 2100
          · 
            by_cases h18 : i < 2087
            · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 2087; omega)
            · 
              by_cases h19 : i < 2093
              · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 2093; omega)
              · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 2100; omega)
          · 
            by_cases h20 : i < 2105
            · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 2105; omega)
            · 
              by_cases h21 : i < 2114
              · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 2114; omega)
              · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 2124; omega)
    · 
      by_cases h22 : i < 2201
      · 
        by_cases h23 : i < 2158
        · 
          by_cases h24 : i < 2137
          · 
            by_cases h25 : i < 2132
            · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 2132; omega)
            · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 2137; omega)
          · 
            by_cases h26 : i < 2144
            · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 2144; omega)
            · 
              by_cases h27 : i < 2151
              · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 2151; omega)
              · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 2158; omega)
        · 
          by_cases h28 : i < 2180
          · 
            by_cases h29 : i < 2165
            · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 2165; omega)
            · 
              by_cases h30 : i < 2173
              · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 2173; omega)
              · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 2180; omega)
          · 
            by_cases h31 : i < 2188
            · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 2188; omega)
            · 
              by_cases h32 : i < 2195
              · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 2195; omega)
              · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 2201; omega)
      · 
        by_cases h33 : i < 2223
        · 
          by_cases h34 : i < 2209
          · 
            by_cases h35 : i < 2205
            · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 2205; omega)
            · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 2209; omega)
          · 
            by_cases h36 : i < 2213
            · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 2213; omega)
            · 
              by_cases h37 : i < 2218
              · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 2218; omega)
              · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 2223; omega)
        · 
          by_cases h38 : i < 2235
          · 
            by_cases h39 : i < 2227
            · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 2227; omega)
            · 
              by_cases h40 : i < 2230
              · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 2230; omega)
              · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 2235; omega)
          · 
            by_cases h41 : i < 2240
            · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 2240; omega)
            · 
              by_cases h42 : i < 2246
              · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 2246; omega)
              · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 2251; omega)
  · 
    by_cases h43 : i < 2373
    · 
      by_cases h44 : i < 2307
      · 
        by_cases h45 : i < 2272
        · 
          by_cases h46 : i < 2260
          · 
            by_cases h47 : i < 2255
            · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 2255; omega)
            · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 2260; omega)
          · 
            by_cases h48 : i < 2264
            · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 2264; omega)
            · 
              by_cases h49 : i < 2267
              · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 2267; omega)
              · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 2272; omega)
        · 
          by_cases h50 : i < 2289
          · 
            by_cases h51 : i < 2277
            · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 2277; omega)
            · 
              by_cases h52 : i < 2283
              · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 2283; omega)
              · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 2289; omega)
          · 
            by_cases h53 : i < 2294
            · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 2294; omega)
            · 
              by_cases h54 : i < 2300
              · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 2300; omega)
              · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 2307; omega)
      · 
        by_cases h55 : i < 2339
        · 
          by_cases h56 : i < 2319
          · 
            by_cases h57 : i < 2314
            · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 2314; omega)
            · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 2319; omega)
          · 
            by_cases h58 : i < 2326
            · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 2326; omega)
            · 
              by_cases h59 : i < 2332
              · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 2332; omega)
              · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 2339; omega)
        · 
          by_cases h60 : i < 2355
          · 
            by_cases h61 : i < 2344
            · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 2344; omega)
            · 
              by_cases h62 : i < 2349
              · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 2349; omega)
              · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 2355; omega)
          · 
            by_cases h63 : i < 2361
            · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 2361; omega)
            · 
              by_cases h64 : i < 2367
              · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 2367; omega)
              · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 2373; omega)
    · 
      by_cases h65 : i < 2439
      · 
        by_cases h66 : i < 2404
        · 
          by_cases h67 : i < 2387
          · 
            by_cases h68 : i < 2380
            · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 2380; omega)
            · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 2387; omega)
          · 
            by_cases h69 : i < 2393
            · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 2393; omega)
            · 
              by_cases h70 : i < 2399
              · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 2399; omega)
              · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 2404; omega)
        · 
          by_cases h71 : i < 2422
          · 
            by_cases h72 : i < 2409
            · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 2409; omega)
            · 
              by_cases h73 : i < 2416
              · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 2416; omega)
              · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 2422; omega)
          · 
            by_cases h74 : i < 2428
            · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 2428; omega)
            · 
              by_cases h75 : i < 2434
              · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 2434; omega)
              · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 2439; omega)
      · 
        by_cases h76 : i < 2468
        · 
          by_cases h77 : i < 2450
          · 
            by_cases h78 : i < 2444
            · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 2444; omega)
            · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 2450; omega)
          · 
            by_cases h79 : i < 2456
            · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 2456; omega)
            · 
              by_cases h80 : i < 2462
              · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 2462; omega)
              · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 2468; omega)
        · 
          by_cases h81 : i < 2483
          · 
            by_cases h82 : i < 2474
            · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 2474; omega)
            · 
              by_cases h83 : i < 2478
              · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 2478; omega)
              · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 2483; omega)
          · 
            by_cases h84 : i < 2489
            · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 2489; omega)
            · 
              by_cases h85 : i < 2494
              · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 2494; omega)
              · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 2500; omega)

end NarP04

end XYXAvoid
