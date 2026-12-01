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
# Shared Narayana Library Verification Part 43 (states 18742..19237)
-/

@[expose] public section

namespace XYXAvoid

section NarP43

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

private def st_18742 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,3,0] [[0,1],[0,1]] [] [] 6 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,3,2] [[0,1],[0,1]] [] [] 6 7),(NF [3,0,3] [[0,1],[0,1]] [] [] 6 7),(NF [3,1,3] [[0,1],[0,1]] [] [] 6 7)]
private def t4 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15403 1 0 2 3 [3,4,0,1,2,5,6,8,7])) (DN (SW 15320 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15320 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DN (SW 15488 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15320 0 2 3 1 [1,2,0,5,6,7,8,3,4])) (DN (SW 15488 0 2 3 1 [1,2,0,5,6,7,8,3,4]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15488 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DN (SW 18114 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15504 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DN (SW 15507 1 2 0 3 [4,3,5,6,0,1,2,8,7]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15507 3 1 0 2 [8,7,3,4,2,0,1,6,5])) (DN (SW 18126 1 0 2 3 [3,4,0,1,2,5,6,8,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15507 2 3 0 1 [6,5,7,8,1,2,0,4,3])) (DN (SW 18126 2 0 3 1 [5,6,1,2,0,7,8,4,3]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 18126 3 0 1 2 [7,8,2,0,1,3,4,6,5])) (DN (SW 19643 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0)))
private theorem t4_ok : checkNarTree certNarTbl st_18742 15 t4 = true := rfl
private def t3 : NarTree := FR 3 t4 (DF 2) (DF 2) (SB (SW 9245 0 1 2 0 [7,2,0,1,8,3,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8715 0 1 2 0 [7,2,0,1,8,3,4,5,6])) (DN (SW 8728 0 1 2 0 [7,2,0,1,8,3,4,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 8736 0 2 1 0 [7,2,1,0,5,6,8,3,4])) (DN (SW 8753 0 1 2 0 [7,2,0,1,8,3,4,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8786 1 2 0 0 [8,4,3,6,5,7,0,1,2])) (DN (SW 8793 1 0 2 0 [8,3,4,7,0,2,1,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 9102 0 2 1 0 [7,2,1,0,5,6,8,3,4])) (DN (SW 9109 0 1 2 0 [7,2,0,1,8,3,4,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0))))
private theorem t3_ok : checkNarTree certNarTbl st_18742 7 t3 = true := checkNarTree_freeze_fast_of rfl t4_ok rfl
private def t2 : NarTree := FR 2 t3 (DF 1) (DF 1) (SB (SW 9245 0 3 1 0 [5,1,2,0,6,7,8,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8715 0 3 1 0 [5,1,2,0,6,7,8,3,4])) (DN (SW 8736 0 1 3 0 [5,1,0,2,3,4,6,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 8728 0 3 1 0 [5,1,2,0,6,7,8,3,4])) (DN (SW 8753 0 3 1 0 [5,1,2,0,6,7,8,3,4]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8786 3 1 0 0 [6,8,7,4,3,5,2,0,1])) (DN (SW 9102 0 1 3 0 [5,1,0,2,3,4,6,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 8793 3 0 1 0 [6,7,8,5,2,1,0,3,4])) (DN (SW 9109 0 3 1 0 [5,1,2,0,6,7,8,3,4]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))
private theorem t2_ok : checkNarTree certNarTbl st_18742 3 t2 = true := checkNarTree_freeze_fast_of rfl t3_ok rfl
private def t1 : NarTree := FR 1 t2 (DF 0) (DF 0) (SB (SW 9245 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8715 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DN (SW 8728 0 2 3 0 [3,0,1,2,4,5,6,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 8736 0 3 2 0 [3,0,2,1,7,8,4,5,6])) (DN (SW 8753 0 2 3 0 [3,0,1,2,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8786 2 3 0 0 [4,6,5,8,7,3,1,2,0])) (DN (SW 8793 2 0 3 0 [4,5,6,3,1,0,2,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 9102 0 3 2 0 [3,0,2,1,7,8,4,5,6])) (DN (SW 9109 0 2 3 0 [3,0,1,2,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DN (SW 1942 0 2 0 0 [7,3,2,0,1,4,5,6])) (DG 6 0)) (DG 1 0)) (DG 2 0)) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))
private theorem t1_ok : checkNarTree certNarTbl st_18742 1 t1 = true := checkNarTree_freeze_fast_of rfl t2_ok rfl
private def t0 : NarTree := FR 0 t1 (DF 3) (DF 0) (SB (SW 9253 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8737 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DN (SW 8739 1 2 3 0 [0,3,4,1,5,6,2,8,7]))) (DL 2)) (BS 3 (BP 3 (DN (SW 8739 3 1 2 0 [2,7,8,0,3,4,1,6,5])) (DN (SW 8757 1 2 3 0 [0,3,4,1,5,6,2,8,7]))) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8739 2 3 1 0 [1,5,6,2,7,8,0,4,3])) (DN (SW 8757 2 3 1 0 [1,5,6,2,7,8,0,4,3]))) (DL 2)) (BS 3 (BP 3 (DN (SW 8757 3 1 2 0 [2,7,8,0,3,4,1,6,5])) (DN (SW 9115 1 2 3 0 [0,3,4,1,5,6,2,8,7]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t0_ok : checkNarTree certNarTbl st_18742 0 t0 = true := checkNarTree_freeze_fast_of rfl t1_ok rfl
private theorem st_18742_ok : ∃ st tr, certNarTbl.get 18742 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18742) (tr := t0) rfl (checkNarRoot_of rfl t0_ok)

private def st_18743 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,3,0] [[0,1],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,3,1] [[0,1],[0,1]] [] [] 6 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,3,2] [[0,1],[0,1]] [] [] 6 7),(NF [3,1,3] [[0,1],[0,1]] [] [] 6 7),(NF [3,2,3] [[0,1],[0,1]] [] [] 6 7)]
private def t9 : NarTree := (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15337 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 15327 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15327 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DN (SW 15492 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15327 0 2 3 1 [1,2,0,6,5,8,7,3,4])) (DN (SW 15492 0 2 1 3 [1,0,2,5,6,3,4,8,7]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15492 0 3 1 2 [2,0,1,7,8,4,3,6,5])) (DN (SW 18115 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15414 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DN (SW 15503 1 2 3 0 [3,4,5,6,7,8,0,1,2]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15503 1 3 2 0 [4,3,7,8,5,6,0,2,1])) (DN (SW 18129 1 2 3 0 [3,4,5,6,7,8,0,1,2]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15503 2 3 1 0 [6,5,8,7,3,4,1,2,0])) (DN (SW 18129 2 1 3 0 [5,6,3,4,8,7,1,0,2]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 18129 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DN (SW 19644 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0)))
private theorem t9_ok : checkNarTree certNarTbl st_18743 15 t9 = true := rfl
private def t8 : NarTree := FR 3 t9 (DF 2) (DF 2) (SB (SW 1574 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [7,4,3,8,5,6])) (DN (SW 1553 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [8,6,5,7,3,4])) (DN (SW 1565 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1551 1 2 0 0 [7,4,3,8,5,6])) (DN (SW 1553 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1553 2 1 0 0 [8,6,5,7,3,4])) (DN (SW 1565 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0))))
private theorem t8_ok : checkNarTree certNarTbl st_18743 7 t8 = true := checkNarTree_freeze_fast_of rfl t9_ok rfl
private def t7 : NarTree := FR 2 t8 (DF 1) (DF 1) (SB (SW 1574 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1551 1 3 0 0 [5,3,4,6,7,8])) (DN (SW 1553 1 3 0 0 [5,3,4,6,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1553 3 1 0 0 [6,8,7,5,4,3])) (DN (SW 1565 1 3 0 0 [5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1551 1 3 0 0 [5,3,4,6,7,8])) (DN (SW 1553 1 3 0 0 [5,3,4,6,7,8]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1553 3 1 0 0 [6,8,7,5,4,3])) (DN (SW 1565 1 3 0 0 [5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))
private theorem t7_ok : checkNarTree certNarTbl st_18743 3 t7 = true := checkNarTree_freeze_fast_of rfl t8_ok rfl
private def t6 : NarTree := FR 1 t7 (DF 0) (DF 0) (SB (SW 1574 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1551 2 3 0 0 [3,5,6,4,8,7])) (DN (SW 1553 2 3 0 0 [3,5,6,4,8,7]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1553 3 2 0 0 [4,7,8,3,6,5])) (DN (SW 1565 2 3 0 0 [3,5,6,4,8,7]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1551 2 3 0 0 [3,5,6,4,8,7])) (DN (SW 1553 2 3 0 0 [3,5,6,4,8,7]))) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1553 3 2 0 0 [4,7,8,3,6,5])) (DN (SW 1565 2 3 0 0 [3,5,6,4,8,7]))) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)))
private theorem t6_ok : checkNarTree certNarTbl st_18743 1 t6 = true := checkNarTree_freeze_fast_of rfl t7_ok rfl
private def t5 : NarTree := FR 0 t6 (SB (SW 9125 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (SB (SW 9271 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9125 1 2 3 0 [0,3,4,1,5,6,2,7,8]))
private theorem t5_ok : checkNarTree certNarTbl st_18743 0 t5 = true := checkNarTree_freeze_fast_of rfl t6_ok rfl
private theorem st_18743_ok : ∃ st tr, certNarTbl.get 18743 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18743) (tr := t5) rfl (checkNarRoot_of rfl t5_ok)

private def sl0 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15344 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15443 0 1 3 2 [0,2,1,3,4,7,8,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15443 0 2 3 1 [1,2,0,5,6,8,7,3,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16939 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15499 1 2 0 3 [4,3,6,5,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 18123 1 0 2 3 [3,4,0,1,2,6,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18123 2 0 1 3 [5,6,1,0,2,4,3,8,7])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 19239 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7835 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DN (SW 6934 2 1 0 0 [8,6,5,7,4,3,1,0,2]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 6934 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DN (SW 8129 1 0 2 0 [7,3,4,0,2,1,8,6,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7834 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DN (SW 7857 1 2 0 0 [7,4,3,8,6,5,0,1,2]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 7857 2 1 0 0 [8,6,5,7,4,3,1,0,2])) (DN (SW 8131 1 2 0 0 [7,4,3,8,6,5,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl0_ok : checkNarSlice certNarTbl 18744 sl0 = true := rfl

private def sl1 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15345 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15441 0 1 3 2 [0,2,1,3,4,7,8,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15436 0 2 3 1 [1,2,0,5,6,7,8,3,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16935 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15505 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 18124 1 0 2 3 [3,4,0,1,2,5,6,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16959 2 3 0 1 [6,5,7,8,1,2,0,4,3])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 19237 3 0 1 2 [7,8,2,0,1,3,4,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5499 0 1 2 0 [7,2,0,1,8,3,5,6])) (DN (SW 5497 0 1 2 0 [7,2,0,1,8,3,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 5502 0 2 1 0 [7,2,1,0,5,6,8,3])) (DN (SW 7801 0 1 2 0 [7,2,0,1,8,3,4,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7838 1 2 0 0 [8,4,3,6,5,7,0,1,2])) (DN (SW 7856 1 0 2 0 [8,3,4,7,0,2,1,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 5682 0 2 1 0 [7,2,1,0,5,6,8,3])) (DN (SW 8126 0 1 2 0 [7,2,0,1,8,3,4,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl1_ok : checkNarSlice certNarTbl 18745 sl1 = true := rfl

private def sl2 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15347 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 12197 0 1 3 2 [0,2,1,3,4,7,8,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15450 0 2 3 1 [1,2,0,6,5,7,8,3,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16933 0 3 1 2 [2,0,1,7,8,3,4,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15464 2 1 3 0 [5,6,4,3,8,7,1,0,2])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16954 1 3 0 2 [4,3,8,7,0,2,1,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16960 2 3 1 0 [6,5,8,7,4,3,1,2,0])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 19236 3 0 1 2 [7,8,2,0,1,4,3,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1439 0 1 0 0 [7,2,0,8,3,4])) (DN (SW 1439 0 1 0 0 [7,2,0,8,3,4]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1893 0 1 0 0 [7,7,2,0,8,8,3,4])) (DN (SW 1893 0 1 0 0 [7,7,2,0,8,8,3,4]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1893 1 0 0 0 [8,8,4,3,7,7,0,2])) (DN (SW 1893 1 0 0 0 [8,8,4,3,7,7,0,2]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1902 0 1 0 0 [7,7,2,0,8,8,3,4])) (DN (SW 1902 0 1 0 0 [7,7,2,0,8,8,3,4]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl2_ok : checkNarSlice certNarTbl 18746 sl2 = true := rfl

private def st_18747 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,3,0] [[0,1],[2]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,3,1] [[0,1],[2]] [] [] 6 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,3,2] [[0,1],[2]] [] [] 6 7),(NF [3,1,3] [[2],[0,1]] [] [] 7 7),(NF [3,2,3] [[2],[0,1]] [] [] 7 7)]
private def t11 : NarTree := (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15349 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 15452 0 1 3 2 [0,2,1,4,3,7,8,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15452 0 2 3 1 [1,2,0,6,5,8,7,3,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16940 0 3 1 2 [2,0,1,7,8,4,3,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12200 1 2 3 0 [3,4,5,6,7,8,0,2])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16956 1 3 2 0 [4,3,7,8,5,6,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16956 2 3 1 0 [6,5,8,7,3,4,1,2,0])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 19238 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1439 1 2 0 0 [7,4,3,8,5,6])) (DN (SW 1893 1 2 0 0 [7,7,4,3,8,8,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1893 2 1 0 0 [8,8,6,5,7,7,3,4])) (DN (SW 1902 1 2 0 0 [7,7,4,3,8,8,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1439 1 2 0 0 [7,4,3,8,5,6])) (DN (SW 1893 1 2 0 0 [7,7,4,3,8,8,5,6]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1893 2 1 0 0 [8,8,6,5,7,7,3,4])) (DN (SW 1902 1 2 0 0 [7,7,4,3,8,8,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 6846 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6))
private theorem t11_ok : checkNarTree certNarTbl st_18747 2 t11 = true := rfl
private def t10 : NarTree := FR 1 t11 (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)
private theorem t10_ok : checkNarTree certNarTbl st_18747 0 t10 = true := checkNarTree_freeze_fast_of rfl t11_ok rfl
private theorem st_18747_ok : ∃ st tr, certNarTbl.get 18747 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18747) (tr := t10) rfl (checkNarRoot_of rfl t10_ok)

private def st_18748 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,3,0] [[1],[0,1]] [] [] 7 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7),(NF [3,1,3] [[0,1],[1]] [] [] 7 7),(NF [3,2,3] [[0,1],[1]] [] [] 7 7)]
private def t13 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 2 0)) (BS 3 (DG 7 1) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16104 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DN (SW 18251 0 3 1 2 [2,0,1,7,8,3,4,5,6]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 9190 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DR 7) (BS 2 (BP 2 (DR 8) (DN (SW 8800 1 2 0 0 [7,4,3,8,6,5,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 7 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1565 0 1 0 0 [5,1,0,6,3,4])) (DG 8 0)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1565 0 2 0 0 [3,0,1,4,5,6])) (DG 7 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))))
private theorem t13_ok : checkNarTree certNarTbl st_18748 1 t13 = true := rfl
private def t12 : NarTree := FR 0 t13 (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DL 2)) (BS 3 (DG 7 1) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DL 2)) (BS 3 (BP 3 (DN (SW 1565 1 2 0 0 [0,3,4,1,6,5])) (DN (SW 1565 1 2 0 0 [0,3,4,1,6,5]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (DR 6) (BS 2 (BP 2 (DR 7) (DN (SW 1565 1 2 0 0 [0,2,3,1,5,4]))) (DL 1))) (DL 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t12_ok : checkNarTree certNarTbl st_18748 0 t12 = true := checkNarTree_freeze_fast_of rfl t13_ok rfl
private theorem st_18748_ok : ∃ st tr, certNarTbl.get 18748 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18748) (tr := t12) rfl (checkNarRoot_of rfl t12_ok)

private def st_18749 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,3,0] [[1],[0,1]] [] [] 7 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [2,0,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,3,2] [[1],[0,1]] [] [] 7 7),(NF [3,0,3] [[0,1],[1]] [] [] 7 7),(NF [3,1,3] [[0,1],[1]] [] [] 7 7)]
private def t15 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16103 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DN (SW 18250 0 3 1 2 [2,0,1,7,8,3,4,5,6]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 3298 0 1 2 0 [7,2,0,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DR 8) (BS 2 (BP 2 (DG 6 0) (DN (SW 8777 0 1 2 0 [7,2,0,1,8,3,4,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 8 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 8677 3 0 1 0 [6,7,8,5,2,1,0,3,4])) (DN (SW 8115 0 3 1 0 [5,1,2,0,6,7,8,3,4]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DR 7) (DN (SW 1809 0 1 0 0 [5,6,1,0,7,3,4]))) (DG 0 0))) (DL 0))))))) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 9100 0 3 2 0 [3,0,2,1,7,8,4,5,6])) (DG 8 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4))))
private theorem t15_ok : checkNarTree certNarTbl st_18749 1 t15 = true := rfl
private def t14 : NarTree := FR 0 t15 (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DL 2)) (BS 3 (DG 8 1) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DL 2)) (BS 3 (BP 3 (DN (SW 4385 3 2 1 0 [2,7,1,6,5,0,3])) (DG 7 0)) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t14_ok : checkNarTree certNarTbl st_18749 0 t14 = true := checkNarTree_freeze_fast_of rfl t15_ok rfl
private theorem st_18749_ok : ∃ st tr, certNarTbl.get 18749 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18749) (tr := t14) rfl (checkNarRoot_of rfl t14_ok)

private def st_18750 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,3,0] [[1],[0,1]] [] [] 7 7),(NF [1,0,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,3,1] [[1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,3,2] [[1],[0,1]] [] [] 7 7),(NF [3,0,3] [[0,1],[1]] [] [] 7 7),(NF [3,1,3] [[0,1],[1]] [] [] 7 7)]
private def t17 : NarTree := (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16102 0 3 1 2 [2,0,1,7,8,3,4,6,5])) (DN (SW 18249 0 3 1 2 [2,0,1,7,8,3,4,6,5]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 8680 3 1 0 0 [6,8,7,5,4,3,2,0,1])) (DN (SW 8118 1 3 0 0 [5,4,3,6,8,7,0,2,1]))) (DG 2 0))) (DG 0 0))) (DL 0))))) (DF 2) (DF 2) (SB (SW 3298 1 0 2 0 [8,4,3,7,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 1595 0 1 0 0 [7,7,2,0,8,3,4]))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (DN (SW 1595 0 1 0 0 [6,6,2,0,7,3,4]))) (DG 0 0))) (DL 0))))))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1514 3 0 0 0 [4,8,7,3,2,0])) (DG 8 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8))))
private theorem t17_ok : checkNarTree certNarTbl st_18750 1 t17 = true := rfl
private def t16 : NarTree := FR 0 t17 (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 3 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (DL 2)) (BS 3 (DG 4 0) (DL 2))) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DL 2)) (BS 3 (BP 3 (DN (SW 1514 3 1 0 0 [2,7,8,0,4,3])) (DG 7 0)) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))
private theorem t16_ok : checkNarTree certNarTbl st_18750 0 t16 = true := checkNarTree_freeze_fast_of rfl t17_ok rfl
private theorem st_18750_ok : ∃ st tr, certNarTbl.get 18750 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18750) (tr := t16) rfl (checkNarRoot_of rfl t16_ok)

private def sl3 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 16105 0 3 1 2 [2,0,1,7,8,4,3,6,5])) (DN (SW 18252 0 3 1 2 [2,0,1,7,8,4,3,6,5]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (SB (SW 3298 1 2 0 0 [7,4,3,8,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 1595 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1514 3 1 0 0 [6,8,7,5,4,3])) (DG 8 0)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1514 3 2 0 0 [4,7,8,3,6,5])) (DG 7 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)))) (SB (SW 6847 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6847 1 2 3 0 [0,3,4,1,5,6,2,7,8])))
]
private theorem sl3_ok : checkNarSlice certNarTbl 18751 sl3 = true := rfl

private def sl4 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 2 0)) (BS 3 (DG 7 1) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 2 0)) (BS 3 (BP 3 (DN (SW 17133 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2470 1 2 0 0 [7,4,8,0,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl4_ok : checkNarSlice certNarTbl 18752 sl4 = true := rfl

private def sl5 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (DG 6 1)) (BS 3 (DG 6 1) (DG 6 1))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 1) (DG 6 1)) (BS 3 (DG 6 1) (DG 6 1))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 6 1)) (BS 3 (DG 7 1) (DG 6 1))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 6 1)) (BS 3 (BP 3 (DN (SW 16125 3 0 1 2 [6,7,8,0,1,2,3,4,5])) (DN (SW 19597 3 0 1 2 [6,7,8,0,1,2,3,4,5]))) (DG 6 1))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 6 1) (DG 6 1)) (BS 3 (DG 6 1) (DG 6 1))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 7 1) (DG 6 1)) (BS 3 (BP 3 (DN (SW 1565 0 1 0 0 [4,1,0,5,2,3])) (DG 8 0)) (DG 6 1))) (DG 0 0))) (DL 0))))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 6 1) (DG 6 1)) (BS 3 (DG 6 1) (DG 6 1))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 6 1)) (BS 3 (BP 3 (DN (SW 1565 0 2 0 0 [2,0,1,3,4,5])) (DG 7 0)) (DG 6 1))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)))) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 7 1)) (BS 3 (DG 7 1) (DG 7 1))) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 7 1)) (BS 3 (BP 3 (DN (SW 1565 1 2 0 0 [0,2,3,1,5,4])) (DG 6 0)) (DG 7 1))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 6874 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (SB (SW 6874 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (SB (SW 6874 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 6874 0 1 2 0 [6,0,1,7,2,3,8,4,5])))
]
private theorem sl5_ok : checkNarSlice certNarTbl 18753 sl5 = true := rfl

private def sl6 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15411 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (BP 3 (DN (SW 15410 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (BS 3 (DG 8 1) (BP 3 (DN (SW 15501 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 7 1) (BP 3 (DN (SW 15501 0 2 1 3 [1,0,4,5,2,3,6,8,7])) (DG 6 0))) (BS 3 (DG 7 1) (BP 3 (DN (SW 18127 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 15501 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0))) (BS 3 (DG 6 1) (BP 3 (DN (SW 18127 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 18127 2 0 1 3 [4,5,1,0,3,2,8,6,7])) (DG 6 0))) (BS 3 (DG 6 1) (BP 3 (DN (SW 19194 3 0 1 2 [6,7,8,0,1,2,3,4,5])) (DG 6 0)))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (SB (SW 7441 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 4187 0 1 2 0 [6,0,1,7,2,8,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl6_ok : checkNarSlice certNarTbl 18754 sl6 = true := rfl

private def sl7 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15410 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6)) (BS 3 (BP 3 (DN (SW 15502 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15502 0 2 1 3 [1,0,4,5,2,3,6,8,7])) (DG 6 0)) (DL 6)) (BS 3 (BP 3 (DN (SW 18128 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15502 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DL 6)) (BS 3 (BP 3 (DN (SW 18128 1 0 2 3 [2,3,0,1,5,4,7,6,8])) (DG 6 0)) (DL 6))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18128 2 0 1 3 [4,5,1,0,3,2,8,6,7])) (DG 6 0)) (DL 6)) (BS 3 (BP 3 (DN (SW 19208 3 0 1 2 [6,7,8,0,1,2,3,4,5])) (DG 6 0)) (DL 6))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7441 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl7_ok : checkNarSlice certNarTbl 18755 sl7 = true := rfl

private def st_18756 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,3,1] [[0,1],[2]] [] [] 6 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,3,2] [[0,1],[2]] [] [] 6 7),(NF [3,0,3] [[2],[0,1]] [] [] 7 7),(NF [3,1,3] [[2],[0,1]] [] [] 7 7),(NF [3,2,3] [[2],[0,1]] [] [] 7 7)]
private def t19 : NarTree := (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15424 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 15506 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15506 0 2 1 3 [1,0,4,5,2,3,6,8,7])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 18131 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12199 1 2 3 0 [2,3,4,5,7,8,6,0])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 16949 1 3 2 0 [3,2,7,8,6,4,5,0,1])) (DG 3 1)) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16949 2 3 1 0 [5,4,8,7,6,2,3,1,0])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 19230 3 1 2 0 [7,8,6,3,2,5,4,0,1])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1439 1 2 0 0 [7,3,2,8,4,5])) (DN (SW 1893 1 2 0 0 [7,7,3,2,8,8,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1893 2 1 0 0 [8,8,5,4,7,7,2,3])) (DN (SW 1902 1 2 0 0 [7,7,3,2,8,8,4,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1439 1 2 0 0 [7,3,2,8,4,5])) (DN (SW 1893 1 2 0 0 [7,7,3,2,8,8,4,5]))) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1893 2 1 0 0 [8,8,5,4,7,7,2,3])) (DN (SW 1902 1 2 0 0 [7,7,3,2,8,8,4,5]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 7982 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))
private theorem t19_ok : checkNarTree certNarTbl st_18756 2 t19 = true := rfl
private def t18 : NarTree := FR 1 t19 (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)
private theorem t18_ok : checkNarTree certNarTbl st_18756 0 t18 = true := checkNarTree_freeze_fast_of rfl t19_ok rfl
private theorem st_18756_ok : ∃ st tr, certNarTbl.get 18756 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18756) (tr := t18) rfl (checkNarRoot_of rfl t18_ok)

private def st_18757 : NState := [(NF [0,1,0] [[0,1],[0,1]] [] [] 6 7),(NF [0,2,0] [[0,1],[0,1]] [] [] 6 7),(NF [1,2,1] [[0,1],[0,1]] [] [] 6 7),(NF [1,3,1] [[1],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[0,1]] [] [] 6 7),(NF [2,3,2] [[1],[0,1]] [] [] 7 7),(NF [3,0,3] [[0,1],[1]] [] [] 7 7),(NF [3,1,3] [[0,1],[1]] [] [] 7 7),(NF [3,2,3] [[0,1],[1]] [] [] 7 7)]
private def t21 : NarTree := (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 3 0) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DG 3 0)) (BS 3 (DG 6 1) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 3 0) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DG 3 0)) (BS 3 (BP 3 (DN (SW 16106 1 3 2 0 [3,2,7,8,6,4,5,0,1])) (DN (SW 18254 1 3 2 0 [3,2,7,8,6,4,5,0,1]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 9274 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 3 0) (DG 3 0))) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DG 3 0)) (BS 3 (BP 3 (DN (SW 6149 1 3 2 0 [0,3,2,7,6,8,1,5])) (DG 6 0)) (DG 3 0))) (DL 1))) (DL 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 6 1) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (BP 3 (DN (SW 1514 3 1 0 0 [5,8,7,4,3,2])) (DG 8 0)) (DG 3 0))) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1514 3 1 0 0 [4,7,6,3,2,1])) (DG 7 0)) (DG 2 0))) (DL 0)))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (DG 5 0) (DL 3)) (BS 3 (DG 6 1) (DL 3))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DL 3)) (BS 3 (BP 3 (DN (SW 1514 3 2 0 0 [3,7,8,2,5,4])) (DG 7 0)) (DL 3))) (DG 1 0))) (DL 0))) (TR (D (BS 2 (BP 2 (BS 3 (DG 4 0) (DL 2)) (BS 3 (BP 3 (DN (SW 1514 3 2 0 0 [2,6,7,1,4,3])) (DG 6 0)) (DL 2))) (DL 0)))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 2))))
private theorem t21_ok : checkNarTree certNarTbl st_18757 8 t21 = true := rfl
private def t20 : NarTree := FR 3 t21 (DF 3) (DF 3) (SB (SW 2532 1 2 0 0 [7,3,2,8,6])) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 1595 1 2 0 0 [7,7,3,2,8,4,5]))) (DG 1 0))) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 1595 1 2 0 0 [6,6,3,2,7,4,5]))) (DL 1))) (DL 0)))) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)))
private theorem t20_ok : checkNarTree certNarTbl st_18757 0 t20 = true := checkNarTree_freeze_fast_of rfl t21_ok rfl
private theorem st_18757_ok : ∃ st tr, certNarTbl.get 18757 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18757) (tr := t20) rfl (checkNarRoot_of rfl t20_ok)

private def sl8 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (DG 4 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 17134 0 3 1 2 [2,0,1,7,8,3,4,6,5])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2470 1 0 2 0 [8,3,7,5,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DN (SW 17135 0 3 1 2 [2,0,1,7,8,3,4,5,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2470 0 1 2 0 [7,0,8,5,6])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 3) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15359 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 15366 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 7 1) (DG 2 0)) (BS 3 (DG 7 1) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 7703 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl8_ok : checkNarSlice certNarTbl 18758 sl8 = true := rfl

private def sl9 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15360 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 12184 0 1 2 3 [0,1,2,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 3289 0 1 2 0 [7,2,0,1,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15361 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 12185 0 1 2 3 [0,1,2,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (DG 4 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 3289 0 1 2 0 [7,2,0,1,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl9_ok : checkNarSlice certNarTbl 18761 sl9 = true := rfl

private def sl10 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15363 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 12183 0 1 2 3 [0,1,2,3,4,6,7,8]))) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 4 0) (DG 2 0)) (BS 3 (DG 4 0) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (DG 2 0)) (BS 3 (DG 2 0) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 3295 1 2 0 0 [7,4,3,8,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15404 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 15415 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6)) (BS 3 (DG 8 1) (DL 6))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 7 1) (DL 6)) (BS 3 (DG 7 1) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (DL 6)) (BS 3 (DG 6 1) (DL 6))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 1) (DL 6)) (BS 3 (DG 6 1) (DL 6))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 7702 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl10_ok : checkNarSlice certNarTbl 18763 sl10 = true := rfl

private def sl11 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15423 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 12190 0 1 2 3 [0,1,2,3,5,6,7,8]))) (DG 3 0)) (BS 3 (DG 5 0) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 3 0) (DG 3 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (DG 3 0)) (BS 3 (DG 5 0) (DG 3 0))) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 3 0) (DG 3 0)) (BS 3 (DG 3 0) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 3291 1 2 0 0 [7,3,2,8,6,0])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3))
]
private theorem sl11_ok : checkNarSlice certNarTbl 18765 sl11 = true := rfl

private def sl12 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12193 0 1 2 3 [0,1,2,3,4,5,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16899 0 2 3 1 [1,2,0,5,6,8,7,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16964 1 2 0 3 [4,3,6,5,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19039 3 2 1 0 [8,7,6,5,4,3,2,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5633 2 0 1 0 [8,5,6,1,2,0,4,3])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 6935 1 0 2 0 [7,3,4,0,2,1,8,6,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7848 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 8031 2 1 0 0 [8,6,5,7,4,3,1,0,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2417 0 1 3 0 [5,0,2,4,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1893 0 1 0 0 [5,5,1,0,6,6,3,4])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2316 0 1 3 0 [5,0,2,6,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 3764 0 3 1 0 [5,2,0,8,7,6,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl12_ok : checkNarSlice certNarTbl 18766 sl12 = true := rfl

private def sl13 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15470 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16898 0 2 3 1 [1,2,0,5,6,7,8,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16957 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19038 2 3 0 1 [6,5,7,8,1,2,0,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2417 1 0 2 0 [8,3,4,2,6])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2422 0 2 1 0 [7,1,0,6,4])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2422 1 2 0 0 [8,4,3,6,1])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3764 1 2 0 0 [8,4,3,6,5,7,0])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 7787 0 1 3 0 [5,1,0,2,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 5507 0 3 1 0 [5,1,2,0,6,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 6892 0 1 3 0 [5,1,0,2,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 6894 0 3 1 0 [5,1,2,0,6,7,8,3,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl13_ok : checkNarSlice certNarTbl 18767 sl13 = true := rfl

private def sl14 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12194 0 1 2 3 [0,1,2,3,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12394 0 2 3 1 [1,2,0,5,6,7,8,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16906 1 2 3 0 [3,4,6,5,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19036 2 3 0 1 [6,5,8,7,1,2,0,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,6,7,1])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,6,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1295 2 0 0 0 [8,8,6,5,1,2])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1295 2 0 0 0 [8,8,6,5,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [6,8,5,2])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [6,8,5,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1295 3 0 0 0 [6,6,8,7,2,1])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1295 3 0 0 0 [6,6,8,7,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 4935 2 3 1 0 [1,5,6,2,8,7,0,3])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl14_ok : checkNarSlice certNarTbl 18768 sl14 = true := rfl

private def sl15 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15474 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16918 0 2 3 1 [1,2,0,6,5,8,7,3,4])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16925 1 2 3 0 [3,4,5,6,7,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19037 2 3 1 0 [6,5,8,7,3,4,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [8,6,7,3])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1295 2 1 0 0 [8,8,6,5,3,4])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [8,6,7,3])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 1295 2 1 0 0 [8,8,6,5,3,4])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [6,8,5,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1295 3 1 0 0 [6,6,8,7,4,3])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [6,8,5,4])) (DG 2 1)) (DG 2 0)) (BS 3 (BP 3 (DN (SW 1295 3 1 0 0 [6,6,8,7,4,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 6854 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl15_ok : checkNarSlice certNarTbl 18769 sl15 = true := rfl

private def sl16 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15476 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16946 0 2 1 3 [1,0,4,5,6,2,3,7,8])) (DG 6 1)) (DG 6 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16946 1 2 0 3 [3,2,5,4,6,0,1,8,7])) (DG 6 1)) (DG 6 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19031 2 3 0 1 [6,4,5,7,8,1,0,3,2])) (DG 6 1)) (DG 6 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2416 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2422 0 2 1 0 [7,1,0,6,3])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2422 1 2 0 0 [8,3,2,6,1])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 3764 0 2 1 0 [7,1,0,6,5,8,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1439 0 1 0 0 [4,1,0,5,2,3])) (DR 6)) (DL 6)) (BS 3 (BP 3 (DN (SW 1893 0 1 0 0 [4,4,1,0,5,5,2,3])) (DR 6)) (DL 6))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1893 1 0 0 0 [5,5,3,2,4,4,0,1])) (DR 6)) (DL 6)) (BS 3 (BP 3 (DN (SW 1902 0 1 0 0 [4,4,1,0,5,5,2,3])) (DR 6)) (DL 6))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl16_ok : checkNarSlice certNarTbl 18770 sl16 = true := rfl

private def sl17 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15477 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16955 0 2 1 3 [1,0,4,5,2,3,6,8,7])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16955 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19020 3 2 0 1 [8,6,7,4,5,1,0,3,2])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1439 0 1 0 0 [4,1,0,5,2,3])) (DG 6 0)) (DL 6)) (BS 3 (BP 3 (DN (SW 1893 0 1 0 0 [4,4,1,0,5,5,2,3])) (DG 6 0)) (DL 6))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1893 1 0 0 0 [5,5,3,2,4,4,0,1])) (DG 6 0)) (DL 6)) (BS 3 (BP 3 (DN (SW 1902 0 1 0 0 [4,4,1,0,5,5,2,3])) (DG 6 0)) (DL 6))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7414 2 0 1 0 [8,4,5,6,1,0,7,3,2])) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl17_ok : checkNarSlice certNarTbl 18771 sl17 = true := rfl

private def sl18 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15478 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 15463 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15463 3 0 2 1 [7,8,1,0,6,4,5,3,2])) (DN (SW 16951 0 2 1 3 [1,0,4,5,6,2,3,7,8]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15463 1 3 2 0 [3,2,8,7,5,6,4,0,1])) (DN (SW 16951 1 2 3 0 [2,3,5,6,4,8,7,0,1]))) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16951 3 2 0 1 [8,7,6,4,5,1,0,3,2])) (DN (SW 19231 2 0 1 3 [4,5,6,1,0,2,3,8,7]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 7792 0 1 3 0 [4,1,0,5,2,3,6,7,8])) (DN (SW 5509 1 3 0 0 [5,2,3,6,8,7,4,0]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 5509 0 1 3 0 [4,1,0,5,2,3,6,7])) (DN (SW 4969 3 0 1 0 [6,7,4,1,0,5,3,2]))) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5509 3 0 1 0 [6,8,7,4,1,0,5,3])) (DN (SW 4969 0 1 3 0 [4,0,5,2,3,6,7,8]))) (DG 3 0)) (BS 3 (BP 3 (DN (SW 4969 1 3 0 0 [5,3,6,8,7,4,0,1])) (DN (SW 8127 0 1 3 0 [4,1,0,5,2,3,6,7,8]))) (DG 3 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl18_ok : checkNarSlice certNarTbl 18772 sl18 = true := rfl

private def sl19 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15479 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16947 0 2 1 3 [1,0,4,5,6,2,3,7,8])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16904 1 2 3 0 [2,3,5,6,4,8,7,0,1])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19026 2 3 0 1 [6,4,5,8,7,1,0,2,3])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,6,7,1])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,6,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2794 0 1 2 0 [7,0,1,3,8,6])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2800 0 2 1 0 [7,1,0,8,6,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [6,8,5,3])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 2803 1 3 0 0 [5,3,6,8,4,0])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [6,8,5,3])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 2802 1 3 0 0 [5,3,6,8,7,0])) (DG 3 1)) (DG 3 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 7984 1 2 3 0 [0,2,3,1,5,4,6,8,7])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl19_ok : checkNarSlice certNarTbl 18773 sl19 = true := rfl

private def sl20 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12213 0 1 3 2 [0,3,2,6,7,8,4,5])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16958 0 2 1 3 [1,0,4,5,2,3,6,8,7])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12395 1 3 2 0 [3,2,7,8,6,4,5,0])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19025 3 2 1 0 [8,7,6,5,4,3,2,1,0])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [5,8,4,3])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 3120 3 0 1 0 [5,8,6,7,1,0])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 3 1 0 0 [5,8,4,3])) (DG 3 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 2802 1 3 0 0 [4,3,5,8,6,0])) (DG 3 1)) (DG 3 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,5,6,1])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,5,6,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 2 1 0 0 [8,5,7,2])) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (DN (SW 2800 0 2 1 0 [6,1,0,8,5,4])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 3) (DF 3) (DF 3)) (SB (SW 7985 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl20_ok : checkNarSlice certNarTbl 18774 sl20 = true := rfl

private def sl21 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 16089 2 3 0 1 [6,5,8,7,1,2,0,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 9095 2 3 0 0 [3,6,5,4,8,7,1,2,0]))) (DG 2 0))) (DG 1 0))) (DL 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 1543 2 0 0 0 [8,6,5,7,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 2 0 0 0 [3,7,5]))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (FR 1 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (BS 3 (BP 3 (DR 6) (DN (SW 1543 3 0 0 0 [6,8,7,5,2,1]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 105 3 0 0 0 [3,5,7]))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (SB (SW 9204 2 3 1 0 [1,5,6,2,8,7,0,3,4])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 2 (BP 2 (BS 3 (DG 6 0) (DL 2)) (DG 5 0)) (DL 1))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5))))
]
private theorem sl21_ok : checkNarSlice certNarTbl 18775 sl21 = true := rfl

private def sl22 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 3 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 16080 2 3 0 1 [6,4,5,8,7,1,0,2,3]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 5968 2 0 1 0 [8,6,4,5,7,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DL 3)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 105 2 0 0 0 [2,7,5]))))) (SB (SW 6860 1 2 3 0 [0,2,3,1,5,4,6,8,7])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 3 (D (BS 1 (BP 1 (BS 2 (DG 2 0) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 3 0)) (DG 4 0)) (DL 1))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 1 (FR 3 (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 0) (BS 3 (BP 3 (DR 6) (DN (SW 5972 3 0 1 0 [6,8,7,4,1,0,5,3]))) (DG 3 0))) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (DG 1 0) (BS 3 (BP 3 (DR 4) (DN (SW 1410 1 3 0 0 [0,3,2,4,6,5]))) (DG 2 0))) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5))))
]
private theorem sl22_ok : checkNarSlice certNarTbl 18776 sl22 = true := rfl

private def sl23 : List NarTree := [
  (FR 3 (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DG 3 0)) (BS 3 (BP 3 (DG 5 1) (DN (SW 16079 3 2 1 0 [8,7,6,5,4,3,2,1,0]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 6861 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DG 2 0) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 5 0) (DG 3 0)) (BS 3 (BP 3 (DG 5 1) (DG 6 0)) (DG 3 0))) (DL 1))) (DL 0))))) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 0) (BS 3 (BP 3 (DR 5) (DN (SW 1543 3 1 0 0 [5,8,7,4,3,2]))) (DG 3 0))) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (DG 1 0) (BS 3 (BP 3 (DR 4) (DN (SW 1410 1 3 0 0 [0,3,2,4,7,5]))) (DG 2 0))) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DG 1 0) (BS 3 (BP 3 (DR 4) (DG 5 0)) (DG 2 0))) (DL 0))))))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 2 (BP 2 (BS 3 (DG 5 0) (DL 3)) (DG 4 0)) (DL 2))) (DF 1) (DF 1) (DF 2) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)))) (DF 3) (DF 3) (DF 5) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 1 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 3 0) (BS 2 (BP 2 (DG 5 0) (DN (SW 1543 2 1 0 0 [8,5,4,7,2,3]))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 105 2 0 0 0 [1,7,5])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7))))
]
private theorem sl23_ok : checkNarSlice certNarTbl 18777 sl23 = true := rfl

private def sl24 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 2 0)) (BS 3 (BP 3 (DG 8 0) (DN (SW 16094 3 2 1 0 [8,7,6,5,4,3,2,1,0]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DR 7) (BS 2 (BP 2 (DR 8) (DN (SW 8689 2 1 0 0 [8,6,5,7,4,3,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 3 (BP 3 (DG 8 0) (DN (SW 1595 0 1 0 0 [5,5,1,0,6,3,4]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 2 0)) (DG 6 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DL 2)) (DG 5 0)) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (DR 6) (BS 2 (BP 2 (DR 7) (DG 4 0)) (DL 1))) (DL 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
]
private theorem sl24_ok : checkNarSlice certNarTbl 18778 sl24 = true := rfl

private def sl25 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 4 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 16093 2 3 0 1 [6,5,7,8,1,2,0,4,3]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DR 8) (BS 2 (BP 2 (DG 6 0) (DN (SW 5986 1 2 0 0 [8,4,3,6,5,7,0,1]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 4 0) (BS 3 (BP 3 (DR 6) (DN (SW 8686 3 0 1 0 [6,7,8,5,2,1,0,3,4]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DG 6 1) (DG 8 0)) (DG 2 0))) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 3 (BP 3 (DR 5) (DG 7 0)) (DG 2 0))) (DL 0))))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)))) (DF 3) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (DG 4 0) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DL 2)) (DG 5 0)) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
]
private theorem sl25_ok : checkNarSlice certNarTbl 18779 sl25 = true := rfl

private def sl26 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 16090 2 3 1 0 [6,5,8,7,3,4,1,2,0]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 4 0) (BS 2 (BP 2 (DG 6 0) (DN (SW 1543 2 1 0 0 [8,6,5,7,3,4]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (BS 3 (BP 3 (DR 6) (DN (SW 1543 3 1 0 0 [6,8,7,5,4,3]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 2 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)))) (SB (SW 6857 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6857 1 2 3 0 [0,3,4,1,5,6,2,7,8])))
]
private theorem sl26_ok : checkNarSlice certNarTbl 18780 sl26 = true := rfl

private def sl27 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 6 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 16084 2 3 0 1 [6,4,5,7,8,1,0,3,2]))) (DG 6 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 8027 0 1 2 0 [7,0,1,8,2,3,4,5,6])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DR 8) (BS 2 (BP 2 (DG 6 0) (DN (SW 5986 0 2 1 0 [7,1,0,6,5,8,2,3]))) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 6 0)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 8) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 3 (D (BS 1 (BP 1 (BS 2 (DG 3 0) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 6 0) (DG 6 0)) (DG 4 0)) (DL 1))) (DL 0))) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (BS 3 (BP 3 (DR 6) (DN (SW 1595 0 1 0 0 [4,4,1,0,5,2,3]))) (DL 6))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))))
]
private theorem sl27_ok : checkNarSlice certNarTbl 18781 sl27 = true := rfl

private def sl28 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 6 1)) (BS 3 (BP 3 (DG 8 0) (DN (SW 16085 3 2 0 1 [8,6,7,4,5,1,0,3,2]))) (DG 6 1))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 3 0) (BS 3 (BP 3 (DG 8 0) (DN (SW 1595 0 1 0 0 [4,4,1,0,5,2,3]))) (DG 6 1))) (DG 0 0))) (DL 0))))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 6 1)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (DG 3 0) (DL 1)) (BS 2 (BP 2 (BS 3 (DG 8 1) (DG 7 1)) (DG 4 0)) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (SB (SW 6875 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 8) (DF 6) (DF 8) (DF 6) (DF 6) (SB (SW 6875 0 1 2 0 [6,0,1,7,2,3,8,4,5])))
]
private theorem sl28_ok : checkNarSlice certNarTbl 18782 sl28 = true := rfl

private def sl29 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 16107 0 2 1 3 [1,0,4,5,6,2,3,7,8]))) (DG 3 0)) (BS 3 (BP 3 (DG 6 1) (DN (SW 18255 0 2 1 3 [1,0,4,5,6,2,3,7,8]))) (DG 3 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (DN (SW 8673 2 0 1 0 [8,6,4,5,7,1,0,2,3])) (DG 6 0)) (DG 1 0))) (DG 0 0))) (DL 0))))) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 8673 2 3 0 0 [2,5,6,4,3,8,7,1,0]))) (DL 3)) (DG 5 0)) (DG 1 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)))) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 1 (FR 3 (D (BS 1 (BP 1 (BS 2 (DG 2 0) (DL 1)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 8673 2 1 3 0 [1,4,5,6,0,2,3,8,7]))) (DG 3 0)) (DG 4 0)) (DL 1))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 7)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)))) (DF 1) (DF 1) (SB (SW 2532 0 1 3 0 [4,1,0,5,6])) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 2 0) (BS 3 (BP 3 (DR 6) (DN (SW 8778 0 1 3 0 [4,1,0,5,2,3,6,7,8]))) (DG 3 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))))
]
private theorem sl29_ok : checkNarSlice certNarTbl 18783 sl29 = true := rfl

private def sl30 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 2 0) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 17136 0 2 1 3 [1,0,4,5,6,2,3,7,8]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 7) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2470 1 3 0 0 [5,3,6,0,1])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15515 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 2 0)) (BS 3 (DG 6 0) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15520 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 6 0)) (BS 3 (DG 6 0) (DG 6 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl30_ok : checkNarSlice certNarTbl 18784 sl30 = true := rfl

private def sl31 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15521 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 3 0)) (BS 3 (BP 3 (DN (SW 11856 0 1 2 3 [0,1,2,3,4,5,6])) (DG 6 1)) (DG 3 0))) (DG 1 0)) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 3291 1 3 0 0 [5,2,3,6,4,0])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15522 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 3 0)) (BS 3 (DG 6 0) (DG 3 0))) (DG 1 0)) (BS 2 (DG 2 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 6) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl31_ok : checkNarSlice certNarTbl 18787 sl31 = true := rfl

private def sl32 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14819 0 1 3 2 [0,2,1,3,5,4,8,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14823 1 2 3 0 [4,5,3,6,7,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9176 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 8713 1 2 3 0 [0,3,4,5,1,6,7,2,8]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9149 1 0 2 0 [8,5,3,4,0,2,1,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9170 1 0 2 0 [8,5,3,4,0,2,1,6,7]))) (SB (SW 9310 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9169 1 0 3 0 [6,4,3,5,0,1,2,7,8]))) (SB (SW 9134 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9182 2 3 0 0 [4,6,7,5,8,3,1,2,0])))
]
private theorem sl32_ok : checkNarSlice certNarTbl 18789 sl32 = true := rfl

private def sl33 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 14800 3 0 2 1 [6,8,7,1,0,5,4,2,3]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 14822 1 3 2 0 [4,3,2,7,8,6,5,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9178 1 2 3 0 [0,2,3,4,1,5,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 8716 1 2 3 0 [0,2,3,4,1,5,7,8,6]))) (DG 4 0))) (DL 1))) (DL 0))))) (SB (SW 9150 1 0 3 0 [5,3,2,4,0,1,7,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9172 1 0 3 0 [5,3,2,4,0,1,7,6,8]))) (SB (SW 9304 0 1 2 0 [6,0,1,7,2,4,3,8,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 9163 1 0 2 0 [7,4,2,3,6,0,1,8,5]))) (SB (SW 9299 0 2 3 0 [2,0,1,3,5,4,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9167 3 0 2 0 [4,7,6,8,2,0,1,3,5])))
]
private theorem sl33_ok : checkNarSlice certNarTbl 18790 sl33 = true := rfl

private def sl34 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14800 1 2 3 0 [4,5,3,7,6,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15328 1 2 3 0 [4,5,3,7,6,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9179 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 8712 1 2 3 0 [0,3,4,5,1,6,7,2,8]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9135 0 1 2 0 [8,2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9254 0 1 2 0 [8,2,0,1,3,5,4,6,7]))) (SB (SW 9133 0 3 1 0 [6,1,2,0,7,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9202 3 0 1 0 [7,8,6,2,1,0,5,3,4]))) (SB (SW 9132 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9195 2 0 3 0 [4,6,7,3,1,0,2,5,8])))
]
private theorem sl34_ok : checkNarSlice certNarTbl 18791 sl34 = true := rfl

private def sl35 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 14800 2 3 0 1 [6,4,5,7,8,0,2,3,1]))) (DG 3 0))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 14821 1 2 3 0 [2,3,1,5,6,4,8,7,0]))) (DG 3 0))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9180 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 8717 1 2 3 0 [0,1,2,3,5,4,6,8,7]))) (DG 3 0))) (DG 2 0))) (DL 0))))) (SB (SW 9307 0 1 2 0 [7,0,8,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 9166 1 0 2 0 [8,3,1,2,7,0,5,4,6]))) (SB (SW 9145 0 1 3 0 [4,0,5,1,2,3,6,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9165 1 0 3 0 [5,2,1,3,4,0,6,8,7]))) (SB (SW 9300 0 2 3 0 [1,0,2,4,5,6,3,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9168 2 0 3 0 [2,5,4,6,1,0,3,7,8])))
]
private theorem sl35_ok : checkNarSlice certNarTbl 18792 sl35 = true := rfl

private def sl36 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 3377 0 1 3 0 [0,2,3,5,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15319 1 3 2 0 [5,4,3,7,8,6,0,2,1]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1551 1 3 0 0 [0,3,5,2,7,6]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9502 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9572 0 1 3 0 [1,0,2,3,4,5,6,7,8]))) (SB (SW 1578 0 1 0 0 [6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1570 1 0 0 0 [7,5,3,6,0,2]))) (SB (SW 1578 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 3 0 0 0 [5,7,6,3,2,0])))
]
private theorem sl36_ok : checkNarSlice certNarTbl 18793 sl36 = true := rfl

private def sl37 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3378 0 1 3 0 [0,2,3,5,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15459 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1439 0 1 0 0 [6,2,0,7,3,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1894 1 0 0 0 [7,7,5,3,6,6,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3334 0 1 3 0 [1,0,2,4,5,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 2466 2 3 0 0 [4,5,7,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl37_ok : checkNarSlice certNarTbl 18794 sl37 = true := rfl

private def sl38 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 3377 0 1 2 0 [0,1,3,4,6,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15324 1 2 3 0 [4,5,3,7,6,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1551 1 2 0 0 [0,3,4,1,7,6]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9314 2 0 1 0 [8,6,7,1,2,0,4,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9198 2 0 1 0 [8,6,7,1,2,0,4,3,5]))) (SB (SW 1578 0 1 0 0 [6,1,0,7,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [7,4,3,6,0,1]))) (SB (SW 1578 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [4,7,6,3,1,0])))
]
private theorem sl38_ok : checkNarSlice certNarTbl 18795 sl38 = true := rfl

private def sl39 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15334 1 0 2 3 [3,4,5,0,1,2,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15328 1 2 3 0 [4,5,3,7,6,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9179 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 8740 2 3 1 0 [1,6,7,2,8,0,4,5,3]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9298 0 1 2 0 [8,2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9254 0 1 2 0 [8,2,0,1,3,5,4,6,7]))) (SB (SW 9296 0 3 1 0 [6,1,2,0,7,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9202 3 0 1 0 [7,8,6,2,1,0,5,3,4]))) (SB (SW 9295 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9195 2 0 3 0 [4,6,7,3,1,0,2,5,8])))
]
private theorem sl39_ok : checkNarSlice certNarTbl 18796 sl39 = true := rfl

private def sl40 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15334 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15321 1 2 3 0 [4,5,3,6,7,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9176 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 8713 1 2 3 0 [0,3,4,5,1,6,7,2,8]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9311 1 0 2 0 [8,5,3,4,0,2,1,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9170 1 0 2 0 [8,5,3,4,0,2,1,6,7]))) (SB (SW 9310 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9169 1 0 3 0 [6,4,3,5,0,1,2,7,8]))) (SB (SW 9297 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9182 2 3 0 0 [4,6,7,5,8,3,1,2,0])))
]
private theorem sl40_ok : checkNarSlice certNarTbl 18797 sl40 = true := rfl

private def sl41 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3377 0 1 2 0 [0,1,3,4,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15438 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3377 0 1 2 0 [0,1,3,4,6,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9441 1 2 0 0 [5,4,3,7,8,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1578 0 1 0 0 [6,1,0,7,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1578 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15346 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15510 1 2 0 3 [4,3,5,0,1,2,7,8,6])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5498 0 1 2 0 [6,2,0,1,7,3,8,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7837 1 2 0 0 [7,4,3,8,5,6,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4233 0 1 3 0 [5,1,0,2,4,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 4231 0 2 3 0 [3,0,1,2,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl41_ok : checkNarSlice certNarTbl 18798 sl41 = true := rfl

private def sl42 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3377 0 1 2 0 [0,1,3,4,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15444 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3377 0 1 2 0 [0,1,3,4,6,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7839 2 1 0 0 [8,7,6,4,5,3,1,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 722 1 3 0 0 [7,4,5,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1578 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15340 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15453 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7783 0 1 2 0 [8,2,0,1,3,5,4,6,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8122 0 1 2 0 [8,2,0,1,3,5,4,6,7]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4232 0 1 3 0 [6,1,0,2,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 4287 2 0 3 0 [4,6,3,0,2,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl42_ok : checkNarSlice certNarTbl 18800 sl42 = true := rfl

private def sl43 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15681 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15457 1 2 3 0 [4,5,3,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5499 0 2 1 0 [7,2,1,0,8,6,3,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5514 2 0 1 0 [8,6,7,1,2,0,3,5]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3113 0 1 3 0 [6,0,2,4,5,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 4287 2 0 3 0 [4,6,3,0,2,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15681 1 0 2 3 [3,4,5,0,1,2,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15448 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5499 1 2 0 0 [7,5,4,3,8,6,0,2]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5504 1 2 0 0 [7,5,4,3,8,6,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 722 1 3 0 0 [6,4,5,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 2466 2 3 0 0 [4,5,7,3,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5))
]
private theorem sl43_ok : checkNarSlice certNarTbl 18802 sl43 = true := rfl

private def sl44 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3378 0 1 3 0 [0,2,3,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15456 1 2 3 0 [4,5,3,6,8,7,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1439 0 1 0 0 [7,2,0,8,3,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1894 1 0 0 0 [8,8,5,3,7,7,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 9235 3 0 1 0 [6,7,8,2,1,0,5,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 2292 0 3 2 0 [3,2,8,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3378 0 1 3 0 [0,2,3,4,6,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15557 2 1 3 0 [5,4,3,8,7,6,1,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1439 0 1 0 0 [6,2,0,7,3,4]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1894 1 0 0 0 [7,7,4,3,6,6,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4286 1 0 3 0 [5,3,4,1,2,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1275 0 3 0 0 [3,0,2,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl44_ok : checkNarSlice certNarTbl 18804 sl44 = true := rfl

private def sl45 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15680 1 0 2 3 [3,4,5,0,1,2,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15461 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7783 1 0 2 0 [8,5,3,4,0,2,1,6,7]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5495 1 2 0 0 [8,5,4,3,6,7,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4275 1 0 3 0 [6,4,3,5,2,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 722 2 3 0 0 [4,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15350 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15466 1 2 3 0 [3,4,5,7,8,6,0,1,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7781 0 1 2 0 [6,2,0,1,7,4,3,8,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 4970 0 1 2 0 [6,0,1,7,4,3,8,5]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 9232 3 0 1 0 [5,8,6,7,2,1,0,4,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1706 3 2 0 0 [4,4,7,8,3,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl45_ok : checkNarSlice certNarTbl 18806 sl45 = true := rfl

private def sl46 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 3377 0 1 2 0 [0,1,2,3,5,6]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15318 1 2 3 0 [3,4,2,6,7,5,8,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1551 1 2 0 0 [0,2,3,1,6,5]))) (DG 4 0))) (DL 1))) (DL 0))))) (SB (SW 9303 0 1 2 0 [8,0,1,2,4,3,5,6,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 9285 0 1 2 0 [8,0,1,2,4,3,5,6,7]))) (SB (SW 1578 0 1 0 0 [5,1,0,6,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [6,3,2,5,0,1]))) (SB (SW 1578 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [3,6,5,2,1,0])))
]
private theorem sl46_ok : checkNarSlice certNarTbl 18808 sl46 = true := rfl

private def sl47 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15334 3 1 0 2 [7,6,8,4,2,3,0,1,5]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15317 1 3 2 0 [4,3,2,7,8,6,5,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9178 1 2 3 0 [0,2,3,4,1,5,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 8972 1 2 3 0 [0,2,3,4,1,5,7,8,6]))) (DG 4 0))) (DL 1))) (DL 0))))) (SB (SW 9312 1 0 3 0 [5,3,2,4,0,1,7,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9172 1 0 3 0 [5,3,2,4,0,1,7,6,8]))) (SB (SW 9304 0 1 2 0 [6,0,1,7,2,4,3,8,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 9163 1 0 2 0 [7,4,2,3,6,0,1,8,5]))) (SB (SW 9299 0 2 3 0 [2,0,1,3,5,4,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9167 3 0 2 0 [4,7,6,8,2,0,1,3,5])))
]
private theorem sl47_ok : checkNarSlice certNarTbl 18809 sl47 = true := rfl

private def sl48 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3377 0 1 2 0 [0,1,2,3,5,6])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15437 1 2 3 0 [3,4,2,6,7,5,8,0,1])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3377 0 1 2 0 [0,1,2,3,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 6938 0 1 2 0 [8,0,1,2,4,3,5,6,7]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (SB (SW 1578 0 1 0 0 [5,1,0,6,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 1578 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15346 1 0 2 3 [2,3,4,0,1,5,7,6,8])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15447 1 2 3 0 [3,4,2,5,7,8,6,0,1])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5498 1 0 2 0 [7,4,2,3,6,0,8,5]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5500 1 2 0 0 [7,4,3,2,8,5,6,0]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (SB (SW 722 1 3 0 0 [5,3,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (SB (SW 3109 0 2 3 0 [2,0,3,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl48_ok : checkNarSlice certNarTbl 18810 sl48 = true := rfl

private def sl49 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 3377 0 1 2 0 [0,1,2,3,4,5])) (DG 6 0)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DG 6 1))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (SB (SW 3897 1 0 2 0 [7,2,6,0,1,8,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1578 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1578 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3398 0 2 3 0 [1,2,4,5,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16971 1 2 3 0 [3,5,4,7,8,6,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [5,8,4,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1295 3 0 0 0 [5,5,8,6,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 2534 2 0 3 0 [3,4,5,0,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,5])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl49_ok : checkNarSlice certNarTbl 18812 sl49 = true := rfl

private def sl50 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3398 0 2 3 0 [1,2,3,5,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18927 2 1 3 0 [4,5,3,8,7,6,1,0,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,5,6,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2316 0 1 2 0 [6,0,1,7,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [5,8,3,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2316 0 1 3 0 [3,0,2,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 3335 0 2 3 0 [0,1,2,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl50_ok : checkNarSlice certNarTbl 18814 sl50 = true := rfl

private def sl51 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15795 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16900 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2417 0 1 2 0 [8,0,1,5,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2793 0 1 2 0 [8,0,1,3,5,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7786 0 1 3 0 [6,1,0,2,3,4,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 8035 3 0 1 0 [7,8,6,2,1,0,5,3,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 449 2 3 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl51_ok : checkNarSlice certNarTbl 18815 sl51 = true := rfl

private def sl52 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 1 2 0 [0,1,3,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16916 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3311 0 1 2 0 [2,0,1,5,6,8])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4590 1 2 0 0 [5,4,3,8,6,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1439 0 1 0 0 [6,1,0,7,3,4])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1894 1 0 0 0 [7,7,4,3,6,6,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1275 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl52_ok : checkNarSlice certNarTbl 18816 sl52 = true := rfl

private def sl53 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 1 2 0 [0,1,3,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16917 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [0,1,3,4,6,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 8028 2 1 0 0 [8,7,6,4,5,3,1,0,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 0 1 3 0 [6,0,2,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2422 1 3 0 0 [7,5,3,8,2])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 1275 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl53_ok : checkNarSlice certNarTbl 18817 sl53 = true := rfl

private def sl54 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 1 2 0 [0,1,3,4,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16944 1 2 0 3 [4,3,6,5,7,0,1,2,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2417 1 0 2 0 [8,3,4,2,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2422 1 2 0 0 [8,4,3,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1439 0 1 0 0 [5,1,0,6,3,4])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1894 1 0 0 0 [6,6,4,3,5,5,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [4,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl54_ok : checkNarSlice certNarTbl 18818 sl54 = true := rfl

private def sl55 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15797 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16962 1 2 0 3 [4,3,5,0,1,2,7,8,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 0 1 3 0 [5,0,2,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2793 0 1 3 0 [5,0,2,3,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7784 0 1 2 0 [6,2,0,1,7,3,4,8,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7849 1 2 0 0 [7,4,3,8,5,6,0,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (SB (SW 4234 0 2 3 0 [3,0,1,2,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl55_ok : checkNarSlice certNarTbl 18819 sl55 = true := rfl

private def sl56 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15472 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18148 1 0 2 3 [3,0,1,2,5,4,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2416 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2316 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7785 0 1 3 0 [4,1,0,2,5,3,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7858 1 0 3 0 [5,3,4,0,1,2,6,8,7])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2722 0 2 3 0 [3,1,2,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl56_ok : checkNarSlice certNarTbl 18820 sl56 = true := rfl

private def sl57 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15795 1 0 2 3 [3,4,5,0,1,2,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16903 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2417 1 0 2 0 [8,3,4,2,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2422 1 2 0 0 [8,4,3,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7786 1 0 3 0 [6,4,3,5,0,1,2,7,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7795 1 3 0 0 [6,4,5,3,7,8,0,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 449 2 3 0 0 [4,7,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl57_ok : checkNarSlice certNarTbl 18821 sl57 = true := rfl

private def sl58 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15799 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16905 1 2 3 0 [3,4,6,7,5,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3311 0 1 2 0 [2,0,1,4,5,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1295 2 0 0 0 [8,8,7,5,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 449 2 3 0 0 [3,7,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [6,6,4,7,8])) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15800 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16969 1 2 3 0 [3,5,6,4,7,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [6,8,4,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2316 0 1 3 0 [4,0,2,5,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [3,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl58_ok : checkNarSlice certNarTbl 18822 sl58 = true := rfl

private def sl59 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 3378 0 1 2 0 [0,1,2,3,5,6]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15458 1 3 2 0 [4,3,2,8,6,7,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1439 0 1 0 0 [5,1,0,6,2,3]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1894 1 0 0 0 [6,6,3,2,5,5,0,1]))) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 3113 0 1 2 0 [8,0,1,4,3,7])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 2466 3 2 0 0 [4,3,6,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 3378 0 1 2 0 [0,1,2,3,5,6]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15454 1 3 2 0 [4,3,2,8,7,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1439 0 1 0 0 [5,1,0,6,2,3]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1894 1 0 0 0 [6,6,3,2,5,5,0,1]))) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 7983 0 1 2 0 [7,0,1,2,4,3,8,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 2292 0 2 3 0 [2,1,6,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl59_ok : checkNarSlice certNarTbl 18824 sl59 = true := rfl

private def sl60 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 1 2 0 [0,1,2,3,5,6])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16915 1 2 3 0 [3,4,2,6,7,5,8,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2417 0 1 2 0 [8,0,1,4,7])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2793 0 1 2 0 [8,0,1,2,4,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1439 0 1 0 0 [5,1,0,6,2,3])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1894 1 0 0 0 [6,6,3,2,5,5,0,1])) (DG 4 1)) (DG 4 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 1275 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl60_ok : checkNarSlice certNarTbl 18826 sl60 = true := rfl

private def sl61 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15797 1 0 2 3 [2,3,4,0,1,5,7,6,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16914 1 3 2 0 [4,3,2,7,8,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 1 0 3 0 [5,2,4,1,8])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3041 1 3 0 0 [5,4,2,8,6,0])) (DG 4 1)) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7784 1 0 2 0 [7,4,2,3,6,0,1,8,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7798 1 2 0 0 [7,4,3,2,8,5,6,0,1])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 688 3 2 0 0 [4,7,8,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl61_ok : checkNarSlice certNarTbl 18827 sl61 = true := rfl

private def sl62 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15680 1 3 0 2 [4,2,3,7,6,8,0,1,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15460 3 1 2 0 [7,8,6,4,3,2,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 7783 1 3 0 0 [5,3,4,2,7,8,6,0,1]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 5495 1 3 0 0 [5,3,4,2,7,8,0,1]))) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 4275 1 0 2 0 [7,4,2,3,1,8,5])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8)) (SB (SW 722 3 2 0 0 [4,7,8,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl62_ok : checkNarSlice certNarTbl 18828 sl62 = true := rfl

private def sl63 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 0 1 2 0 [0,1,2,3,5,6])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16919 1 2 3 0 [3,4,2,6,5,8,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3378 0 1 2 0 [0,1,2,3,5,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 6940 0 1 2 0 [7,0,1,2,4,3,8,5,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 1 0 3 0 [6,2,4,1,8])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3041 1 3 0 0 [6,4,2,8,7,0])) (DG 4 1)) (DG 4 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 1275 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl63_ok : checkNarSlice certNarTbl 18829 sl63 = true := rfl

private def sl64 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 15350 3 0 1 2 [6,7,8,0,1,2,5,3,4]))) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 5 1) (DN (SW 15455 3 1 2 0 [7,8,6,2,5,4,3,0,1]))) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DR 5) (DN (SW 7781 3 0 1 0 [5,8,6,7,3,1,0,4,2]))) (DL 5))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DR 5) (DN (SW 7788 3 1 0 0 [5,8,7,6,4,2,3,0,1]))) (DL 5))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 9233 2 0 3 0 [2,4,3,5,1,0,8,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 2292 0 2 1 0 [6,1,5,7,2])) (DF 5) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5)),
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15826 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16968 1 2 3 0 [2,4,5,3,7,8,6,0,1])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3032 0 1 3 0 [3,0,4,5,6,8])) (DR 5)) (DL 5))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3054 1 3 0 0 [4,5,8,6,0,1])) (DR 5)) (DL 5))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [2,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1002 1 2 0 0 [7,7,2,8,5])) (DF 5) (DF 5) (DF 5))
]
private theorem sl64_ok : checkNarSlice certNarTbl 18830 sl64 = true := rfl

private def sl65 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 15334 2 1 3 0 [5,6,4,2,3,1,8,7,0]))) (DG 3 0))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 15316 1 2 3 0 [2,3,1,5,6,4,8,7,0]))) (DG 3 0))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9180 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 8973 1 2 3 0 [0,1,2,3,5,4,6,8,7]))) (DG 3 0))) (DG 2 0))) (DL 0))))) (SB (SW 9307 0 1 2 0 [7,0,8,1,3,2,4,5,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 9166 1 0 2 0 [8,3,1,2,7,0,5,4,6]))) (SB (SW 9306 0 1 3 0 [4,0,5,1,2,3,6,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9165 1 0 3 0 [5,2,1,3,4,0,6,8,7]))) (SB (SW 9300 0 2 3 0 [1,0,2,4,5,6,3,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9168 2 0 3 0 [2,5,4,6,1,0,3,7,8])))
]
private theorem sl65_ok : checkNarSlice certNarTbl 18832 sl65 = true := rfl

private def sl66 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15681 1 2 0 3 [2,1,3,5,4,6,0,8,7])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15445 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5499 1 0 2 0 [8,3,1,2,7,0,5,6]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5503 1 2 0 0 [8,3,2,1,6,4,7,0]))) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 5580 0 1 3 0 [4,0,5,2,3,6,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)) (SB (SW 722 2 3 0 0 [2,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15346 1 2 0 3 [2,1,3,5,4,0,7,8,6])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15446 1 2 3 0 [2,3,1,5,4,7,8,6,0])) (DG 3 1)) (DG 3 0))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5498 1 0 2 0 [7,3,1,2,6,0,8,5]))) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 2 1) (DN (SW 5500 1 2 0 0 [7,3,2,1,8,5,6,0]))) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (SB (SW 722 1 3 0 0 [5,2,3,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)) (SB (SW 3109 0 2 3 0 [1,0,2,3,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl66_ok : checkNarSlice certNarTbl 18833 sl66 = true := rfl

private def sl67 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15472 1 0 2 3 [1,2,3,0,5,4,6,8,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16913 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2416 1 0 2 0 [8,1,2,7,6])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3041 1 2 0 0 [8,2,1,6,4,0])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7785 1 0 3 0 [5,2,1,3,4,0,6,8,7])) (DG 3 1)) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7797 1 3 0 0 [5,2,3,1,6,8,7,4,0])) (DG 3 1)) (DG 3 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 688 2 3 0 0 [2,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl67_ok : checkNarSlice certNarTbl 18835 sl67 = true := rfl

private def sl68 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 3377 1 2 0 0 [4,3,6,5,0,1]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15332 3 1 2 0 [7,8,4,3,6,5,2,0,1]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,3,4,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1551 1 2 0 0 [0,3,4,1,6,5]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9229 1 0 2 0 [7,3,4,0,2,1,8,6,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9199 1 0 2 0 [7,3,4,0,2,1,8,6,5]))) (SB (SW 1578 0 1 0 0 [5,1,0,6,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [6,4,3,5,0,1]))) (SB (SW 1578 0 2 0 0 [3,0,1,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [4,6,5,3,1,0])))
]
private theorem sl68_ok : checkNarSlice certNarTbl 18836 sl68 = true := rfl

private def sl69 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15403 1 0 2 3 [3,4,0,1,2,5,6,8,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15504 1 2 0 3 [4,3,5,6,0,1,2,8,7]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9181 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 8737 1 2 3 0 [0,3,4,1,5,6,2,8,7]))) (DL 2))) (DL 1))) (DL 0))))) (SB (SW 9228 1 0 2 0 [8,3,4,7,0,2,1,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9196 1 0 2 0 [8,3,4,7,0,2,1,5,6]))) (SB (SW 9228 3 0 1 0 [6,7,8,5,2,1,0,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9196 3 0 1 0 [6,7,8,5,2,1,0,3,4]))) (SB (SW 9228 2 0 3 0 [4,5,6,3,1,0,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9196 2 0 3 0 [4,5,6,3,1,0,2,7,8])))
]
private theorem sl69_ok : checkNarSlice certNarTbl 18837 sl69 = true := rfl

private def sl70 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15345 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15505 1 2 0 3 [4,3,5,6,0,1,2,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5499 0 1 2 0 [7,2,0,1,8,3,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5514 1 0 2 0 [8,3,7,0,2,1,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4232 0 1 3 0 [5,1,0,2,4,6,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 2292 0 3 2 0 [3,2,8,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl70_ok : checkNarSlice certNarTbl 18838 sl70 = true := rfl

private def sl71 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15403 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15320 1 2 3 0 [3,4,2,5,6,8,7,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 9177 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 8715 1 2 3 0 [0,2,3,4,1,5,6,8,7]))) (DG 4 0))) (DL 1))) (DL 0))))) (SB (SW 9216 1 0 2 0 [8,4,2,3,7,0,1,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 9164 1 0 2 0 [8,4,2,3,7,0,1,5,6]))) (SB (SW 9217 1 0 3 0 [5,3,2,4,0,1,6,8,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9171 1 0 3 0 [5,3,2,4,0,1,6,8,7]))) (SB (SW 9219 3 0 2 0 [4,8,7,2,0,1,3,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9174 3 0 2 0 [4,8,7,2,0,1,3,6,5])))
]
private theorem sl71_ok : checkNarSlice certNarTbl 18839 sl71 = true := rfl

private def sl72 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15345 1 0 2 3 [2,3,4,0,1,5,6,8,7])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15436 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5499 1 0 2 0 [8,4,2,3,7,0,5,6]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5502 1 2 0 0 [8,4,3,2,5,6,7,0]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (SB (SW 5618 1 0 3 0 [5,3,2,4,1,6,8,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 722 2 3 0 0 [3,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3377 1 2 0 0 [4,3,6,5,0,1])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15496 1 2 0 3 [4,3,6,5,0,1,2,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3377 1 2 0 0 [4,3,6,5,0,1]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7834 1 2 0 0 [7,4,3,8,6,5,0,1,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 1578 0 1 0 0 [5,1,0,6,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1578 0 2 0 0 [3,0,1,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl72_ok : checkNarSlice certNarTbl 18840 sl72 = true := rfl

private def sl73 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3378 1 0 3 0 [3,4,0,2,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15465 2 1 3 0 [5,6,4,3,8,7,1,0,2])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1439 0 1 0 0 [7,2,0,8,3,4]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1894 1 0 0 0 [8,8,4,3,7,7,0,2]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (SB (SW 9230 1 0 3 0 [5,3,4,0,1,2,6,8,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 3113 0 2 3 0 [3,1,2,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl73_ok : checkNarSlice certNarTbl 18842 sl73 = true := rfl

private def sl74 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 3377 1 2 0 0 [3,2,6,5,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15322 1 2 3 0 [3,4,2,6,5,8,7,0,1]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,2,3,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1551 1 2 0 0 [0,2,3,1,6,5]))) (DG 4 0))) (DL 1))) (DL 0))))) (SB (SW 9209 0 2 1 0 [7,1,0,8,5,6,2,3,4])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 9197 2 0 1 0 [8,5,6,7,1,0,3,2,4]))) (SB (SW 1578 0 1 0 0 [5,1,0,6,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [6,3,2,5,0,1]))) (SB (SW 1578 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [3,6,5,2,1,0])))
]
private theorem sl74_ok : checkNarSlice certNarTbl 18843 sl74 = true := rfl

private def sl75 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3377 1 2 0 0 [3,2,6,5,0,1])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15442 1 2 3 0 [3,4,2,6,5,8,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3377 1 2 0 0 [3,2,6,5,0,1]))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 6937 0 2 1 0 [7,1,0,8,5,6,2,3,4]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (SB (SW 722 1 3 0 0 [6,3,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 1578 0 2 0 0 [2,0,1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl75_ok : checkNarSlice certNarTbl 18844 sl75 = true := rfl

private def sl76 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1]))) (BP 3 (DG 6 0) (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 15326 3 1 2 0 [7,8,6,3,2,5,4,0,1]))))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DG 6 0) (DN (SW 1551 1 2 0 0 [0,2,3,1,5,4]))))) (DL 1))) (DL 0))))) (SB (SW 7034 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7066 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6)) (SB (SW 1578 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [5,3,2,4,0,1]))) (SB (SW 1578 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [3,5,4,2,1,0])))
]
private theorem sl76_ok : checkNarSlice certNarTbl 18845 sl76 = true := rfl

private def sl77 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1]))) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 15326 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DL 6))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1551 1 2 0 0 [0,2,3,1,5,4]))) (DL 6))) (DL 1))) (DL 0))))) (SB (SW 7066 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7066 1 0 2 0 [7,2,3,6,0,1,8,5,4]))) (SB (SW 1578 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [5,3,2,4,0,1]))) (SB (SW 1578 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [3,5,4,2,1,0])))
]
private theorem sl77_ok : checkNarSlice certNarTbl 18846 sl77 = true := rfl

private def sl78 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1])) (DR 6)) (BP 3 (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1])) (DR 6)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 15497 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DR 6)))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (SB (SW 7468 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 3897 1 0 2 0 [7,2,6,0,1,8,4])) (DF 6) (DF 6) (DF 6)) (SB (SW 1578 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1578 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1])) (DG 6 0)) (DL 6))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15497 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DL 6))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7468 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (SB (SW 1578 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1578 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl78_ok : checkNarSlice certNarTbl 18847 sl78 = true := rfl

private def sl79 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1])) (DG 6 0)))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DG 6 1))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (SB (SW 3897 1 0 2 0 [7,2,6,0,1,8,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1578 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 1578 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 0) (DF 0) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 3377 1 2 0 0 [3,2,5,4,0,1]))))) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (DG 6 1))) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7034 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1570 1 0 0 0 [5,3,2,4,0,1]))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1570 2 0 0 0 [3,5,4,2,1,0]))) (DF 0) (DF 0) (SB (SW 1571 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl79_ok : checkNarSlice certNarTbl 18849 sl79 = true := rfl

private def sl80 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15470 0 1 3 2 [0,2,1,3,4,7,8,5,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16957 1 3 0 2 [4,3,7,8,0,2,1,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7787 0 1 2 0 [7,2,0,1,3,4,8,5,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 6892 0 1 2 0 [7,2,0,1,3,4,8,5,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 1 0 3 0 [6,3,4,1,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2422 1 3 0 0 [6,4,3,8,2])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2534 3 0 2 0 [4,7,8,0,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl80_ok : checkNarSlice certNarTbl 18851 sl80 = true := rfl

private def sl81 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 1 0 2 0 [3,4,0,1,6,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16964 1 2 0 3 [4,3,6,5,0,1,2,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3378 1 0 2 0 [3,4,0,1,6,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7848 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 0 1 3 0 [5,0,2,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2316 0 1 3 0 [5,0,2,6,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2722 0 3 2 0 [3,2,1,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl81_ok : checkNarSlice certNarTbl 18852 sl81 = true := rfl

private def sl82 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15345 1 3 0 2 [4,2,3,8,7,0,1,5,6]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15441 1 3 2 0 [4,3,2,8,7,5,6,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 5499 1 3 0 0 [5,3,4,2,6,8,0,1]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 5497 1 3 0 0 [5,3,4,2,6,8,0,1]))) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 722 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 2466 3 2 0 0 [4,3,5,2,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl82_ok : checkNarSlice certNarTbl 18853 sl82 = true := rfl

private def sl83 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 1 0 2 0 [2,3,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16899 1 2 3 0 [3,4,2,6,5,8,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3378 1 0 2 0 [2,3,0,1,6,5])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 6935 0 1 2 0 [7,0,1,2,4,3,8,5,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 1 0 3 0 [6,2,4,1,8])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3041 1 3 0 0 [6,4,2,8,7,0])) (DG 4 1)) (DG 4 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 449 3 2 0 0 [4,8,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl83_ok : checkNarSlice certNarTbl 18854 sl83 = true := rfl

private def sl84 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15796 1 0 2 3 [2,3,4,0,1,5,6,8,7])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16898 1 2 3 0 [3,4,2,5,6,8,7,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2417 0 1 2 0 [7,0,1,4,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2422 1 2 0 0 [8,3,2,6,1])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7787 1 0 3 0 [5,3,2,4,0,1,6,8,7])) (DG 4 1)) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 5507 1 3 0 0 [5,3,4,2,6,7,0,1])) (DG 4 1)) (DG 4 0))) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 449 2 3 0 0 [3,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl84_ok : checkNarSlice certNarTbl 18855 sl84 = true := rfl

private def sl85 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 3378 1 0 2 0 [2,3,0,1,5,4]))) (DG 6 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 1) (DN (SW 15506 3 1 0 2 [8,7,2,3,0,1,6,5,4]))) (DG 6 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DR 6) (DN (SW 1439 0 1 0 0 [4,1,0,5,2,3]))) (DL 6))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DR 6) (DN (SW 1894 1 0 0 0 [5,5,3,2,4,4,0,1]))) (DL 6))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 2292 0 2 1 0 [7,1,6,8,3])) (DF 6) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1275 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15478 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15462 1 3 2 0 [3,2,8,7,5,6,4,0,1]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 7792 0 1 3 0 [4,1,0,5,2,3,6,7,8]))) (DG 3 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 5509 3 0 1 0 [6,8,7,4,1,0,5,3]))) (DG 3 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 3113 0 1 2 0 [7,0,1,3,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 4286 3 0 2 0 [3,7,8,0,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl85_ok : checkNarSlice certNarTbl 18856 sl85 = true := rfl

private def sl86 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15479 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16904 1 2 3 0 [2,3,5,6,4,8,7,0,1])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,6,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2794 0 1 2 0 [7,0,1,3,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (SB (SW 449 2 3 0 0 [2,6,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,8])) (DF 1) (DF 1) (DF 1))
]
private theorem sl86_ok : checkNarSlice certNarTbl 18858 sl86 = true := rfl

private def sl87 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12194 0 1 2 3 [0,1,2,3,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16906 1 2 3 0 [3,4,6,5,8,7,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 589 2 0 0 0 [8,6,7,1])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1295 2 0 0 0 [8,8,6,5,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 589 3 0 0 0 [6,8,5,2])) (DG 2 1)) (DG 2 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1295 3 0 0 0 [6,6,8,7,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 449 2 3 0 0 [3,6,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl87_ok : checkNarSlice certNarTbl 18859 sl87 = true := rfl

private def sl88 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 3378 1 0 2 0 [2,3,0,1,6,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15454 1 3 2 0 [4,3,2,8,7,6,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 1439 0 1 0 0 [5,1,0,6,2,3]))) (DG 4 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 5503 1 3 0 0 [6,3,4,2,8,7,5,0]))) (DG 4 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 9210 0 1 2 0 [7,0,1,2,4,3,8,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 2292 0 2 3 0 [2,1,6,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl88_ok : checkNarSlice certNarTbl 18860 sl88 = true := rfl

private def sl89 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 1 0 2 0 [2,3,0,1,5,4])) (DG 6 1)) (DG 6 0)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16945 1 2 0 3 [3,2,5,4,6,0,1,8,7])) (DG 6 1)) (DG 6 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2416 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2422 1 2 0 0 [8,3,2,6,1])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1439 0 1 0 0 [4,1,0,5,2,3])) (DR 6)) (DL 6))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1894 1 0 0 0 [5,5,3,2,4,4,0,1])) (DR 6)) (DL 6))) (DG 0 0))) (DL 0))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [3,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl89_ok : checkNarSlice certNarTbl 18861 sl89 = true := rfl

private def sl90 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 3378 1 0 2 0 [2,3,0,1,5,4]))) (DL 6)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 15451 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DL 6)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1439 0 1 0 0 [4,1,0,5,2,3]))) (DL 6))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1894 1 0 0 0 [5,5,3,2,4,4,0,1]))) (DL 6))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 6853 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 8)) (SB (SW 1275 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3378 1 0 2 0 [2,3,0,1,5,4])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16953 1 2 0 3 [3,2,5,4,0,1,7,8,6])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1439 0 1 0 0 [4,1,0,5,2,3])) (DG 6 0)) (DL 6))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1894 1 0 0 0 [5,5,3,2,4,4,0,1])) (DG 6 0)) (DL 6))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7445 2 0 1 0 [8,4,5,6,1,0,7,3,2])) (DF 6) (DF 6) (DF 6)) (SB (SW 1275 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl90_ok : checkNarSlice certNarTbl 18862 sl90 = true := rfl

private def sl91 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15741 0 2 3 1 [1,2,0,5,6,8,7,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 5632 2 1 0 0 [8,6,5,7,4,3,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8339 2 0 1 0 [8,5,6,1,2,0,7,4,3]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0)))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1543 0 1 0 0 [5,1,0,6,3,4]))) (DG 2 0))) (DG 0 0))) (DL 5))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8)))) (SB (SW 6162 0 2 3 0 [3,0,1,4,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (DL 3))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)))) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1543 2 1 0 0 [1,5,6,0,4,3]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 105 2 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
]
private theorem sl91_ok : checkNarSlice certNarTbl 18864 sl91 = true := rfl

private def sl92 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15739 0 2 3 1 [1,2,0,5,6,7,8,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 5612 0 1 2 0 [7,2,0,1,8,3,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5965 0 2 1 0 [7,2,1,0,6,8,3,4]))) (DG 1 0))) (DG 0 0))) (DL 7))))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 4396 3 1 0 0 [6,8,4,3,5,0,1]))) (DG 2 0))) (DG 0 0))) (DL 5))) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (SB (SW 6164 2 0 3 0 [4,5,3,1,0,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (DL 3))) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 105 0 0 0 0 [3,4,1]))))) (DF 3) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 4393 3 1 2 0 [2,8,0,3,4,1,5]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 105 2 0 0 0 [2,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
]
private theorem sl92_ok : checkNarSlice certNarTbl 18865 sl92 = true := rfl

private def sl93 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15742 0 2 3 1 [1,2,0,6,5,8,7,3,4]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1543 2 1 0 0 [8,6,5,7,3,4]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0)))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1543 3 1 0 0 [6,8,7,5,4,3]))) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6)))) (SB (SW 6162 2 3 0 0 [3,5,6,4,8,7,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (BP 0 (DG 0 0) (DG 0 0)))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)))) (SB (SW 7064 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (SB (SW 7064 1 2 3 0 [0,3,4,1,5,6,2,7,8])))
]
private theorem sl93_ok : checkNarSlice certNarTbl 18866 sl93 = true := rfl

private def sl94 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 7 0) (DN (SW 15790 3 0 2 1 [7,8,1,0,5,6,4,2,3]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8338 0 2 1 0 [7,1,0,8,5,6,2,3,4]))) (DG 1 0))) (DG 0 0))) (DL 7))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 7 0) (DN (SW 1543 0 1 0 0 [5,1,0,6,2,3]))) (DG 4 0))) (DG 0 0))) (DL 5))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8)))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 7 0) (DN (SW 1543 2 1 0 0 [1,5,6,0,3,2]))) (DG 4 0))) (DL 1))) (DL 0))) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (SB (SW 6161 0 2 3 0 [2,0,1,3,5,6,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (DL 2))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
]
private theorem sl94_ok : checkNarSlice certNarTbl 18867 sl94 = true := rfl

private def sl95 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DG 1 0))) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 1) (DN (SW 16091 0 2 1 3 [1,0,5,6,2,3,4,7,8]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 8341 0 2 1 0 [7,1,0,6,5,8,2,3,4]))) (DG 1 0))) (DG 0 0))) (DL 7))))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DR 6) (DN (SW 8341 3 0 1 0 [6,7,8,1,0,5,4,2,3]))) (DG 4 0))) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)))) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 6 1) (DN (SW 8341 2 3 1 0 [1,6,5,7,8,0,3,4,2]))) (DG 4 0))) (DL 1))) (DL 0))) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)))) (SB (SW 6160 0 2 3 0 [2,0,1,3,6,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 0)) (DL 2))) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))))
]
private theorem sl95_ok : checkNarSlice certNarTbl 18868 sl95 = true := rfl

private def sl96 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 3398 0 1 2 0 [0,1,2,3,5,6]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 18150 3 0 1 2 [8,0,1,4,2,3,7,5,6]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 589 1 0 0 0 [6,3,5,0]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 2803 0 1 3 0 [5,0,6,3,7,8]))) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 589 2 0 0 0 [3,6,2,1]))) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 2803 0 2 3 0 [2,1,3,6,4,8]))) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 2722 0 1 2 0 [8,0,1,4,3,7])) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 8) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl96_ok : checkNarSlice certNarTbl 18869 sl96 = true := rfl

private def sl97 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15799 3 0 1 2 [6,7,8,0,1,4,2,3,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 16902 3 1 2 0 [7,8,6,4,3,2,5,0,1]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 3311 3 0 1 0 [8,6,7,1,4,3]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 3120 1 3 0 0 [5,3,4,2,8,6]))) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 449 1 2 0 0 [7,3,8])) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 3 2 0 0 [4,4,8,3,5])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 15350 2 3 0 1 [6,4,5,7,8,0,2,3,1]))) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 15449 2 3 1 0 [6,5,4,8,7,2,3,1,0]))) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DR 3) (DN (SW 7781 2 3 0 0 [2,5,6,4,3,8,7,1,0]))) (DL 3))) (DL 2)) (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DR 3) (DN (SW 5501 2 3 0 0 [2,5,6,4,3,7,1,0]))) (DL 3))) (DL 2))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 5581 0 1 2 0 [7,0,8,3,2,4,5,6])) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3) (DF 3)) (SB (SW 2292 0 1 3 0 [4,0,2,6,8])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl97_ok : checkNarSlice certNarTbl 18870 sl97 = true := rfl

private def sl98 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15800 2 0 1 3 [4,5,6,0,2,1,3,7,8])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 16901 2 1 3 0 [5,6,4,2,3,1,8,7,0])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 589 1 0 0 0 [8,3,7,0]))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (DN (SW 3120 1 2 0 0 [8,3,2,1,6,4]))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 3) (DF 3) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 449 1 3 0 0 [5,3,6])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 2 3 0 0 [2,2,6,3,8])) (DF 0) (DF 0) (DF 0)),
  (FR 3 (FR 2 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 15826 2 0 1 3 [4,5,0,2,1,3,8,6,7])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 2 1) (BS 3 (BP 3 (DN (SW 16963 2 1 0 3 [5,4,2,1,3,0,8,7,6])) (DG 3 1)) (DG 3 0))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DN (SW 3032 2 0 3 0 [2,4,1,3,8,7])) (DR 3)) (DL 3))) (DL 2)) (BS 2 (BP 2 (DR 2) (BS 3 (BP 3 (DN (SW 3120 3 2 0 0 [3,7,8,6,5,4])) (DR 3)) (DL 3))) (DL 2))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 688 1 3 0 0 [5,2,3,8])) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1002 2 1 0 0 [8,8,5,7,3])) (DF 3) (DF 3) (DF 3))
]
private theorem sl98_ok : checkNarSlice certNarTbl 18872 sl98 = true := rfl

private def st_18874 : NState := [(NF [0,1,0] [[0,1],[2]] [] [] 6 5),(NF [0,2,0] [[0,1],[2]] [] [] 7 5),(NF [0,3,0] [[0,1],[2]] [] [] 7 5),(NF [1,0,1] [[2],[0,1]] [] [] 6 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,0,2] [[2],[0,1]] [] [] 6 7),(NF [2,3,2] [[2],[2]] [] [] 7 7),(NF [3,0,3] [[2],[0,1]] [] [] 6 7)]
private def t23 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16909 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18995 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3037 0 1 2 0 [8,0,1,5,4,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3341 1 2 0 0 [5,4,3,7,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3036 0 3 1 0 [6,2,0,7,5,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4291 3 0 1 0 [7,8,1,0,5,3,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7796 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8030 2 3 0 0 [4,7,6,5,8,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
private theorem t23_ok : checkNarTree certNarTbl st_18874 1 t23 = true := rfl
private def t22 : NarTree := FR 0 t23 (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4253 2 3 1 0 [1,6,7,2,0,4,5])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,4,3,1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 247 1 3 0 0 [0,3,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 163 2 0 0 0 [0,2,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)
private theorem t22_ok : checkNarTree certNarTbl st_18874 0 t22 = true := checkNarTree_freeze_fast_of rfl t23_ok rfl
private theorem st_18874_ok : ∃ st tr, certNarTbl.get 18874 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18874) (tr := t22) rfl (checkNarRoot_of rfl t22_ok)

private def st_18875 : NState := [(NF [0,1,0] [[0,1],[2]] [] [] 6 5),(NF [0,2,0] [[0,1],[2]] [] [] 7 5),(NF [0,3,0] [[0,1],[2]] [] [] 7 7),(NF [1,0,1] [[2],[0,1]] [] [] 6 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,0,2] [[2],[0,1]] [] [] 6 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [2,3,2] [[2],[2]] [] [] 7 7)]
private def t25 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16907 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18991 1 2 3 0 [4,5,3,7,8,6,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4589 0 1 2 0 [2,0,1,3,5,4,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3341 1 2 0 0 [5,4,3,8,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [7,4,6,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3125 1 3 0 0 [7,4,5,3,8,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [4,7,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3125 2 3 0 0 [4,7,8,6,5,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
private theorem t25_ok : checkNarTree certNarTbl st_18875 1 t25 = true := rfl
private def t24 : NarTree := FR 0 t25 (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,4,3,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,5,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 91 2 0 0 0 [0,2,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)
private theorem t24_ok : checkNarTree certNarTbl st_18875 0 t24 = true := checkNarTree_freeze_fast_of rfl t25_ok rfl
private theorem st_18875_ok : ∃ st tr, certNarTbl.get 18875 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18875) (tr := t24) rfl (checkNarRoot_of rfl t24_ok)

private def st_18876 : NState := [(NF [0,1,0] [[0,1],[2]] [] [] 6 5),(NF [0,2,0] [[0,1],[2]] [] [] 7 5),(NF [0,3,0] [[0,1],[2]] [] [] 7 7),(NF [1,0,1] [[2],[0,1]] [] [] 6 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [2,3,2] [[2],[2]] [] [] 7 7),(NF [3,1,3] [[2],[2]] [] [] 7 7)]
private def t27 : NarTree := (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16910 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18992 1 2 3 0 [4,5,3,6,7,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4589 0 1 2 0 [2,0,1,3,5,4,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3341 1 2 0 0 [5,4,3,7,0,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4271 1 0 3 0 [6,4,3,5,0,1,7])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3125 1 3 0 0 [6,4,5,3,7,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,7,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,5,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
private theorem t27_ok : checkNarTree certNarTbl st_18876 2 t27 = true := rfl
private def t26 : NarTree := FR 1 t27 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [4,6,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2801 0 2 3 0 [3,1,4,6,7,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (TR (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 91 2 0 0 0 [0,2,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t26_ok : checkNarTree certNarTbl st_18876 0 t26 = true := checkNarTree_freeze_fast_of rfl t27_ok rfl
private theorem st_18876_ok : ∃ st tr, certNarTbl.get 18876 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18876) (tr := t26) rfl (checkNarRoot_of rfl t26_ok)

private def st_18877 : NState := [(NF [0,1,0] [[0,1],[2]] [] [] 6 5),(NF [0,2,0] [[0,1],[2]] [] [] 7 5),(NF [1,0,1] [[2],[0,1]] [] [] 6 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,0,2] [[2],[0,1]] [] [] 6 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [2,3,2] [[2],[2]] [] [] 7 7),(NF [3,0,3] [[2],[0,1]] [] [] 6 7)]
private def t29 : NarTree := (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16920 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18990 1 2 3 0 [3,4,2,6,7,5,8,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3037 0 1 2 0 [8,0,1,4,3,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2796 0 1 2 0 [8,0,1,4,3,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (TR (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,6])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,4,3,1,7])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [6,3,5,0])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3125 1 3 0 0 [6,3,4,2,7,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1))
private theorem t29_ok : checkNarTree certNarTbl st_18877 2 t29 = true := rfl
private def t28 : NarTree := FR 1 t29 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [3,6,2,1])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3125 2 3 0 0 [3,6,7,5,4,0])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (TR (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 91 2 0 0 0 [0,1,4])) (DR 2)) (DL 2)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t28_ok : checkNarTree certNarTbl st_18877 0 t28 = true := checkNarTree_freeze_fast_of rfl t29_ok rfl
private theorem st_18877_ok : ∃ st tr, certNarTbl.get 18877 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18877) (tr := t28) rfl (checkNarRoot_of rfl t28_ok)

private def st_18878 : NState := [(NF [0,1,0] [[0,1],[2]] [] [] 6 5),(NF [0,2,0] [[0,1],[2]] [] [] 7 5),(NF [1,0,1] [[2],[0,1]] [] [] 6 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [3,0,3] [[2],[0,1]] [] [] 6 7),(NF [3,1,3] [[2],[2]] [] [] 7 7),(NF [3,2,3] [[2],[2]] [] [] 7 7)]
private def t31 : NarTree := (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16923 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18989 1 3 2 0 [4,3,2,7,8,6,5,0,1])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5617 1 0 3 0 [5,3,2,4,0,1,6,8])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3341 1 3 0 0 [3,4,2,8,0,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (TR (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 1 0 0 0 [7,4,6,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2801 0 1 2 0 [6,0,7,4,3,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,6,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4))
private theorem t31_ok : checkNarTree certNarTbl st_18878 2 t31 = true := rfl
private def t30 : NarTree := FR 1 t31 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [3,5,2,1])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3125 3 2 0 0 [4,7,8,6,3,0])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (TR (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 91 2 0 0 0 [0,1,3])) (DR 2)) (DL 2)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0)
private theorem t30_ok : checkNarTree certNarTbl st_18878 0 t30 = true := checkNarTree_freeze_fast_of rfl t31_ok rfl
private theorem st_18878_ok : ∃ st tr, certNarTbl.get 18878 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18878) (tr := t30) rfl (checkNarRoot_of rfl t30_ok)

private def sl99 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16924 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18994 3 1 2 0 [7,8,6,3,2,5,4,0,1])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [5,3,4,0])) (DG 6 0)) (DL 6)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1295 1 0 0 0 [5,5,3,2,0,1])) (DG 6 0)) (DL 6)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [3,5,2,1])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1295 2 0 0 0 [3,3,5,4,1,0])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (TR (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 6 0)) (DL 6)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,3,2])) (DG 4 0)) (DL 4)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 91 2 0 0 0 [0,1,3])) (DG 4 0)) (DL 4)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7274 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6))
]
private theorem sl99_ok : checkNarSlice certNarTbl 18879 sl99 = true := rfl

private def sl100 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16908 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18993 1 2 3 0 [4,5,3,7,6,8,0,1,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4285 2 0 1 0 [8,6,7,2,0,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3136 2 1 0 0 [8,7,6,5,3,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [7,4,6,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3341 1 3 0 0 [4,5,3,8,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [4,7,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1295 2 0 0 0 [4,4,7,6,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 4936 2 1 3 0 [1,6,7,0,4,3,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl100_ok : checkNarSlice certNarTbl 18880 sl100 = true := rfl

private def st_18881 : NState := [(NF [0,1,0] [[0,1],[2]] [] [] 6 5),(NF [1,0,1] [[2],[0,1]] [] [] 6 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,0,2] [[2],[0,1]] [] [] 6 7),(NF [2,1,2] [[2],[2]] [] [] 7 7),(NF [2,3,2] [[2],[2]] [] [] 7 7),(NF [3,0,3] [[2],[0,1]] [] [] 6 7),(NF [3,1,3] [[2],[2]] [] [] 7 7)]
private def t33 : NarTree := (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16967 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18988 1 2 3 0 [2,3,1,5,6,4,8,7,0])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9088 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 1 0 0 0 [8,3,7,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4276 1 2 0 0 [8,3,2,1,6,4,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,7,3])) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [5,2,4,0])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2801 0 1 3 0 [4,0,5,2,3,6])) (DG 3 1)) (DG 3 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 2) (DF 2) (DF 2))
private theorem t33_ok : checkNarTree certNarTbl st_18881 2 t33 = true := rfl
private def t32 : NarTree := FR 1 t33 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3053 0 2 3 0 [1,2,4,5,6,3])) (DR 3)) (DL 3)) (DR 2)) (DL 2)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3125 2 3 0 0 [2,5,6,4,3,0])) (DR 3)) (DL 3)) (DR 2)) (DL 2))) (DL 0))) (TR (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1077 2 3 0 0 [0,3,2,4,1])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)
private theorem t32_ok : checkNarTree certNarTbl st_18881 0 t32 = true := checkNarTree_freeze_fast_of rfl t33_ok rfl
private theorem st_18881_ok : ∃ st tr, certNarTbl.get 18881 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18881) (tr := t32) rfl (checkNarRoot_of rfl t32_ok)

private def sl101 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16911 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 19004 3 1 2 0 [7,8,4,3,6,5,2,0,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4929 1 0 2 0 [7,3,4,0,1,8,6,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 8029 1 2 0 0 [7,4,3,8,6,5,0,1,2])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [6,4,5,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1295 1 0 0 0 [6,6,4,3,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [4,6,3,1])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1295 2 0 0 0 [4,4,6,5,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 4936 1 2 3 0 [0,3,4,1,6,5,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl101_ok : checkNarSlice certNarTbl 18882 sl101 = true := rfl

private def sl102 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16912 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18943 2 3 0 1 [6,5,7,8,1,2,0,4,3])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3035 0 1 2 0 [7,0,1,8,4,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3136 1 2 0 0 [8,4,3,6,5,1])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3035 0 3 1 0 [5,2,0,6,8,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3136 3 1 0 0 [6,8,7,4,3,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3035 0 2 3 0 [3,1,2,4,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3136 2 3 0 0 [4,6,5,8,7,2])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 4938 1 2 3 0 [0,3,4,1,5,6,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl102_ok : checkNarSlice certNarTbl 18883 sl102 = true := rfl

private def sl103 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16921 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18944 3 2 0 1 [8,7,5,6,1,0,4,3,2])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3035 0 2 1 0 [7,1,0,8,6,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3136 2 1 0 0 [8,6,5,4,2,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [6,3,5,0])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3341 1 3 0 0 [3,4,2,8,0,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [3,6,2,1])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1295 2 0 0 0 [3,3,6,5,1,0])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 4937 2 1 3 0 [1,5,6,0,3,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl103_ok : checkNarSlice certNarTbl 18884 sl103 = true := rfl

private def sl104 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16922 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18942 3 1 0 2 [8,7,4,2,3,0,1,6,5])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 589 1 0 0 0 [8,4,7,0])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2796 0 1 2 0 [7,0,1,4,3,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4271 1 0 3 0 [5,3,2,4,0,1,6])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3125 1 3 0 0 [5,3,4,2,6,1])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [3,5,2,1])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 2801 0 2 3 0 [2,1,3,5,6,4])) (DR 4)) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 6891 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl104_ok : checkNarSlice certNarTbl 18885 sl104 = true := rfl

private def sl105 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16924 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 18994 3 1 2 0 [7,8,6,3,2,5,4,0,1])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 589 1 0 0 0 [5,3,4,0])) (DG 6 0)) (DL 6)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1295 1 0 0 0 [5,5,3,2,0,1])) (DG 6 0)) (DL 6)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 589 2 0 0 0 [3,5,2,1])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1295 2 0 0 0 [3,3,5,4,1,0])) (DG 6 0)) (DL 6)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7274 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (SB (SW 4937 1 2 3 0 [0,2,3,1,5,4,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl105_ok : checkNarSlice certNarTbl 18886 sl105 = true := rfl

private def sl106 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 12213 3 0 1 2 [7,0,1,4,2,3,5,6]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 16958 3 2 0 1 [8,7,5,6,1,0,4,3,2]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 589 1 0 0 0 [6,3,5,0]))) (DG 4 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 4 1) (DN (SW 3120 1 3 0 0 [6,3,4,2,8,7]))) (DG 4 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (SB (SW 2291 0 2 1 0 [7,1,8,6,4])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 3 2 0 0 [4,4,8,3,6])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15479 3 0 1 2 [7,8,0,1,4,2,3,6,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 16947 3 1 0 2 [8,7,4,2,3,0,1,6,5]))) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 589 2 0 0 0 [3,5,2,1]))) (DL 4)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DR 4) (DN (SW 2803 0 2 3 0 [2,1,3,5,4,7]))) (DL 4)) (DG 1 1)) (DG 1 0))) (DL 0)))) (DF 0) (DF 0) (DF 0)) (SB (SW 688 1 2 0 0 [8,4,3,6])) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 3 1 0 0 [6,6,8,5,3])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl106_ok : checkNarSlice certNarTbl 18887 sl106 = true := rfl

private def sl107 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 15474 3 0 1 2 [6,7,8,0,1,2,3,4,5]))) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 16918 3 1 2 0 [7,8,6,3,2,5,4,0,1]))) (DL 6)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DN (SW 589 1 0 0 0 [5,3,4,0]))) (DL 6)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 3 (BP 3 (DG 6 0) (DN (SW 1295 1 0 0 0 [5,5,3,2,0,1]))) (DL 6)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 589 2 0 0 0 [3,5,2,1]))) (DL 6)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DN (SW 1295 2 0 0 0 [3,3,5,4,1,0]))) (DL 6)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 6854 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 7)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16965 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2455 0 2 3 0 [3,1,2,4,8])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl107_ok : checkNarSlice certNarTbl 18889 sl107 = true := rfl

private def sl108 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16966 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 3114 0 2 3 0 [2,1,3,6,4,8])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17168 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2455 2 3 0 0 [4,7,6,5,0])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17169 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2455 0 2 3 0 [3,1,2,4,8])) (DF 0) (DF 0) (DF 0))
]
private theorem sl108_ok : checkNarSlice certNarTbl 18891 sl108 = true := rfl

private def sl109 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17171 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5605 0 1 2 0 [6,2,0,1,7,3,4,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2455 0 2 3 0 [3,1,2,4,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17172 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 341 0 2 0 0 [3,1,5])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (DL 3)))) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4261 0 1 2 0 [7,2,0,1,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8) (DF 0) (DF 0) (DF 0))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4260 0 1 3 0 [4,1,0,2,5,6,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0))
]
private theorem sl109_ok : checkNarSlice certNarTbl 18894 sl109 = true := rfl

private def sl110 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3401 2 1 3 0 [5,6,3,4,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 341 2 3 0 0 [3,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0))))) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (SB (SW 4115 2 1 3 0 [1,5,6,3,4,8,7])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))
]
private theorem sl110_ok : checkNarSlice certNarTbl 18896 sl110 = true := rfl

private def st_18897 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,2,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,3,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,0,2] [[2,0],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[2,0]] [] [] 1 7)]
private def t36 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17569 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 12459 0 1 3 2 [0,2,1,3,5,4,8,7])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 12635 1 2 0 3 [4,3,5,6,7,1,2,8])) (DG 2 1)) (BP 3 (DN (SW 11722 0 1 2 3 [0,1,2,4,6,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12443 0 1 2 3 [0,1,2,3,4,5,6,7])) (DG 2 1)) (BP 3 (DN (SW 11950 0 1 3 2 [0,2,1,3,5,4,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11950 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1)) (BP 3 (DN (SW 11948 0 1 2 3 [0,1,2,3,4,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6220 0 1 2 0 [8,2,0,1,3,5,4,7])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4575 3 0 1 0 [7,6,1,0,5,3,4])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 6))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t36_ok : checkNarTree certNarTbl st_18897 3 t36 = true := rfl
private def t35 : NarTree := FR 1 t36 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 2 0 0 0 [4,6,0])) (DG 2 1)) (BP 3 (DN (SW 213 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 2 3 0 0 [4,7])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 213 2 0 0 0 [4,6])) (DG 2 1)) (BP 3 (DN (SW 216 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t35_ok : checkNarTree certNarTbl st_18897 1 t35 = true := checkNarTree_freeze_fast_of rfl t36_ok rfl
private def t34 : NarTree := FR 0 t35 (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 6099 1 2 3 0 [0,3,4,5,1,6,7,8])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0)
private theorem t34_ok : checkNarTree certNarTbl st_18897 0 t34 = true := checkNarTree_freeze_fast_of rfl t35_ok rfl
private theorem st_18897_ok : ∃ st tr, certNarTbl.get 18897 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18897) (tr := t34) rfl (checkNarRoot_of rfl t34_ok)

private def st_18898 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,2,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,3,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[2,0]] [] [] 7 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[0,1],[2,0]] [] [] 7 7)]
private def t38 : NarTree := (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17565 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 17530 3 1 0 2 [8,5,3,4,2,0,1,7,6])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11954 2 1 3 0 [6,7,5,3,8,1,2])) (DG 2 1)) (BP 3 (DN (SW 2600 2 1 3 0 [6,7,4,5,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11953 0 1 2 3 [0,1,2,3,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 2600 0 1 3 0 [0,2,3,5,8])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2600 0 1 2 0 [0,1,3,4,6])) (DG 2 1)) (BP 3 (DN (SW 2600 0 1 2 0 [0,1,3,4,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9065 1 0 2 0 [8,5,3,4,0,2,1,6,7])) (DG 1 1)) (BP 2 (DG 7 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 8170 1 3 0 0 [6,4,5,3,7,8,0,2,1])) (DG 2 1)) (DL 7)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9064 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0))
private theorem t38_ok : checkNarTree certNarTbl st_18898 2 t38 = true := rfl
private def t37 : NarTree := FR 1 t38 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 0 2 0 0 [3,1,6])) (DG 2 1)) (BP 3 (DN (SW 213 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 2 3 0 0 [4,7])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 2 3 0 0 [4,7,8])) (DG 2 1)) (BP 3 (DN (SW 216 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 2) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)
private theorem t37_ok : checkNarTree certNarTbl st_18898 0 t37 = true := checkNarTree_freeze_fast_of rfl t38_ok rfl
private theorem st_18898_ok : ∃ st tr, certNarTbl.get 18898 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18898) (tr := t37) rfl (checkNarRoot_of rfl t37_ok)

private def st_18899 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,2,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,0,2] [[2,0],[2,0]] [] [] 1 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[0,1],[2,0]] [] [] 7 7)]
private def t41 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17566 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 11954 3 1 0 2 [8,7,3,4,0,6,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 17798 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 11722 0 1 2 3 [0,1,2,4,5,6])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12444 0 1 2 3 [0,1,2,3,4,5,6,8])) (DG 2 1)) (BP 3 (DN (SW 11951 0 1 3 2 [0,2,1,3,4,8,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11717 0 1 2 3 [0,1,2,3,4,8])) (DG 2 1)) (BP 3 (DN (SW 11949 0 1 2 3 [0,1,2,3,4,5,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3151 0 1 2 0 [7,0,1,8,4,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6120 1 0 2 0 [8,3,4,7,0,2,1,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4574 3 1 0 0 [6,8,4,3,5,0,1])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t41_ok : checkNarTree certNarTbl st_18899 3 t41 = true := rfl
private def t40 : NarTree := FR 1 t41 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 0 3 0 0 [3,2,8])) (DG 2 1)) (BP 3 (DN (SW 213 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 2 3 0 0 [4,6])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 213 2 0 0 0 [4,5])) (DG 2 1)) (BP 3 (DN (SW 216 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t40_ok : checkNarTree certNarTbl st_18899 1 t40 = true := checkNarTree_freeze_fast_of rfl t41_ok rfl
private def t39 : NarTree := FR 0 t40 (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 5714 1 2 3 0 [0,3,4,1,5,2,8,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 1) (DF 0)
private theorem t39_ok : checkNarTree certNarTbl st_18899 0 t39 = true := checkNarTree_freeze_fast_of rfl t40_ok rfl
private theorem st_18899_ok : ∃ st tr, certNarTbl.get 18899 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18899) (tr := t39) rfl (checkNarRoot_of rfl t39_ok)

private def st_18900 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,2,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,0,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[0,1],[2,0]] [] [] 7 7),(NF [3,2,3] [[2,0],[2,0]] [] [] 1 7)]
private def t44 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17567 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 12445 3 1 0 2 [7,6,8,3,4,2,0,1])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 12460 0 1 2 3 [0,1,2,3,4,5,7,8])) (DG 2 1)) (BP 3 (DN (SW 11719 3 1 2 0 [7,8,6,3,0,1])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 12448 0 1 2 3 [0,1,2,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 11951 0 1 3 2 [0,2,1,3,4,7,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11717 0 1 2 3 [0,1,2,3,4,7])) (DG 2 1)) (BP 3 (DN (SW 11949 0 1 2 3 [0,1,2,3,4,5,7])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3150 0 1 2 0 [6,0,1,7,4,8])) (DG 1 1)) (BP 2 (DN (SW 4311 2 0 1 0 [8,5,1,0,7,4,3])) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5721 1 2 0 0 [7,4,3,8,6,0,1,2])) (DG 1 1)) (DL 8)) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 4) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 6221 0 1 3 0 [5,1,0,2,3,4,7,8])) (DG 2 1)) (BP 3 (DG 8 0) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 5))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t44_ok : checkNarTree certNarTbl st_18900 3 t44 = true := rfl
private def t43 : NarTree := FR 1 t44 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 0 3 0 0 [3,2,7])) (DG 2 1)) (BP 3 (DN (SW 213 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 213 2 0 0 0 [4,5])) (DG 2 1)) (BP 3 (DN (SW 216 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 1) (DF 4) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 7) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0)
private theorem t43_ok : checkNarTree certNarTbl st_18900 1 t43 = true := checkNarTree_freeze_fast_of rfl t44_ok rfl
private def t42 : NarTree := FR 0 t43 (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 3 (FR 1 (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 5714 1 2 3 0 [0,3,4,1,5,2,7,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 1) (DF 0)
private theorem t42_ok : checkNarTree certNarTbl st_18900 0 t42 = true := checkNarTree_freeze_fast_of rfl t43_ok rfl
private theorem st_18900_ok : ∃ st tr, certNarTbl.get 18900 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18900) (tr := t42) rfl (checkNarRoot_of rfl t42_ok)

private def st_18901 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [0,3,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,0,2] [[2,0],[2,0]] [] [] 1 7),(NF [2,1,2] [[0,1],[2,0]] [] [] 7 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[0,1],[2,0]] [] [] 7 7)]
private def t47 : NarTree := (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17568 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (BP 3 (DN (SW 12450 3 1 0 2 [8,7,3,2,0,1,6,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 12447 2 1 0 3 [5,4,6,3,1,0,8,7])) (DG 2 1)) (BP 3 (DN (SW 11719 2 1 3 0 [5,6,4,3,0,2])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 11953 0 1 2 3 [0,1,2,3,5,6,8])) (DG 2 1)) (BP 3 (DN (SW 11718 0 1 3 2 [0,2,1,3,8,5])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 11718 0 1 2 3 [0,1,2,3,5,8])) (DG 2 1)) (BP 3 (DN (SW 11716 0 1 2 3 [0,1,2,3,5,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3153 0 1 2 0 [7,0,1,8,5,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5723 1 0 2 0 [8,3,7,0,2,1,5,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DG 2 0)) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3153 3 1 0 0 [6,8,7,5,0,1])) (DG 2 1)) (BP 3 (DN (SW 3149 0 1 3 0 [4,0,2,5,6,8])) (DG 2 1))) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5722 1 0 3 0 [5,3,4,0,1,2,6,8])) (DG 2 1)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (DL 4))) (DF 2) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1))
private theorem t47_ok : checkNarTree certNarTbl st_18901 3 t47 = true := rfl
private def t46 : NarTree := FR 1 t47 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 0 2 0 0 [3,1,5])) (DG 2 1)) (BP 3 (DN (SW 213 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 213 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 429 0 2 0 0 [3,1,5])) (DG 2 1)) (BP 3 (DN (SW 216 0 3 0 0 [3,2])) (DG 2 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1)) (BP 3 (DN (SW 216 0 2 0 0 [3,1])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 2) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 5) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)
private theorem t46_ok : checkNarTree certNarTbl st_18901 1 t46 = true := checkNarTree_freeze_fast_of rfl t47_ok rfl
private def t45 : NarTree := FR 0 t46 (DF 0) (DF 3) (DF 0) (DF 0) (TR (FR 2 (FR 3 (FR 1 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8171 1 3 2 0 [0,3,2,8,7,1,5,6,4])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0)
private theorem t45_ok : checkNarTree certNarTbl st_18901 0 t45 = true := checkNarTree_freeze_fast_of rfl t46_ok rfl
private theorem st_18901_ok : ∃ st tr, certNarTbl.get 18901 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18901) (tr := t45) rfl (checkNarRoot_of rfl t45_ok)

private def st_18902 : NState := [(NF [0,1,0] [[0,1],[2,0]] [] [] 1 5),(NF [0,2,0] [[2,0],[2,0]] [] [] 1 7),(NF [1,0,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,2,1] [[2,0],[0,1]] [] [] 7 7),(NF [1,3,1] [[2,0],[0,1]] [] [] 7 7),(NF [2,1,2] [[0,1],[2,0]] [] [] 7 7),(NF [2,3,2] [[2,0],[2,0]] [] [] 1 7),(NF [3,0,3] [[2,0],[2,0]] [] [] 1 7),(NF [3,1,3] [[0,1],[2,0]] [] [] 7 7)]
private def t49 : NarTree := (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17570 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (BP 3 (DN (SW 17398 3 1 0 2 [8,7,4,2,3,0,1,6,5])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 17398 2 1 3 0 [5,6,3,4,2,8,7,1,0])) (DG 6 1)) (BP 3 (DN (SW 2600 2 1 3 0 [5,6,3,4,8])) (DG 6 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17398 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (BP 3 (DN (SW 2600 3 1 0 0 [8,7,4,2,0])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 2600 0 1 2 0 [0,1,2,3,5])) (DG 6 1)) (BP 3 (DN (SW 2600 0 1 2 0 [0,1,2,3,5])) (DG 6 1))) (DG 1 1))) (DG 0 1)) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9061 1 0 2 0 [8,4,2,3,7,0,1,5,6])) (DG 1 1)) (BP 2 (DG 6 0) (DG 1 1))) (DG 0 1)) (DG 0 0)) (DR 7)) (DL 7)))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 9061 1 3 0 0 [5,3,4,2,6,8,7,0,1])) (DR 6)) (DL 6)) (DG 0 1)) (DG 0 0)) (DG 1 0)) (BP 0 (DG 1 0) (DG 1 0)))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 2) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9061 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DG 6 1)) (BP 3 (DG 7 0) (DG 6 1))) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 1) (DF 0))
private theorem t49_ok : checkNarTree certNarTbl st_18902 2 t49 = true := rfl
private def t48 : NarTree := FR 1 t49 (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 348 0 2 0 0 [2,1,5])) (DG 6 1)) (BP 3 (DN (SW 213 2 3 0 0 [3,6])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 213 0 2 0 0 [2,1])) (DG 6 1)) (BP 3 (DN (SW 216 2 3 0 0 [3,6])) (DG 6 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))) (BP 0 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 213 3 0 0 0 [4,7])) (DG 6 1)) (BP 3 (DN (SW 216 3 0 0 0 [4,7])) (DG 6 1))) (DG 1 1)) (BP 2 (BS 3 (BP 3 (DN (SW 216 0 2 0 0 [2,1])) (DG 6 1)) (BP 3 (DN (SW 216 0 2 0 0 [2,1])) (DG 6 1))) (DG 1 1))) (BS 2 (DG 1 0) (DG 1 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 3) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)
private theorem t48_ok : checkNarTree certNarTbl st_18902 0 t48 = true := checkNarTree_freeze_fast_of rfl t49_ok rfl
private theorem st_18902_ok : ∃ st tr, certNarTbl.get 18902 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_18902) (tr := t48) rfl (checkNarRoot_of rfl t48_ok)

private def sl111 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 14743 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15895 0 2 1 3 [1,0,2,3,4,5,6,8,7]))))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 7) (DF 0) (SB (SW 4631 0 2 3 0 [0,1,2,4,6,8,7])) (DF 0) (DF 7) (DF 0) (DF 0) (SB (SW 9593 0 2 3 0 [0,1,2,3,4,5,6,8,7]))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 14747 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15898 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1)))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (SB (SW 484 0 2 0 0 [0,1,4])) (DF 0) (DF 7) (DF 0) (DF 7) (DF 0) (DF 0) (DF 7)) (DF 2) (SB (SW 1770 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2))
]
private theorem sl111_ok : checkNarSlice certNarTbl 18903 sl111 = true := rfl

private def sl112 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14749 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (SB (SW 1571 0 2 0 0 [6,2,1,8,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 0 2 0 0 [6,2,1,8,3,5]))) (DG 1 0)) (DR 7)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 9578 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 7)) (SB (SW 1466 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1772 0 3 0 0 [3,3,1,2,5,6,8]))) (SB (SW 1466 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1772 2 3 0 0 [1,1,3,5,2,8,6]))),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14750 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 2174 1 0 2 0 [7,6,1,5]))) (DG 1 0)) (DR 7)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 7) (DF 0) (SB (SW 2577 0 2 3 0 [0,1,2,4,7])) (DF 0) (DF 0) (DF 7)) (SB (SW 724 0 3 0 0 [3,1,2,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 724 2 3 0 0 [1,3,5,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 2))
]
private theorem sl112_ok : checkNarSlice certNarTbl 18905 sl112 = true := rfl

private def sl113 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 14757 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16279 3 0 2 1 [6,8,7,2,1,0,5,3,4])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 7) (DF 0) (DF 4) (DF 0) (DF 7) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 2) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14758 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17076 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 6) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1337 2 3 0 0 [1,1,3,5,2,8])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 1)) (SB (SW 485 0 2 0 0 [0,1,3])) (DF 0) (DF 4) (DF 0) (DF 7) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1002 0 2 0 0 [6,6,1,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1))
]
private theorem sl113_ok : checkNarSlice certNarTbl 18907 sl113 = true := rfl

private def sl114 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 14744 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16349 2 0 1 3 [3,4,5,1,0,2,8,6,7]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (DG 0 0))))) (DF 4) (DF 0) (SB (SW 4632 0 2 3 0 [0,1,2,3,4,5,7])) (DF 0) (DF 4) (DF 0) (DF 0) (SB (SW 4636 0 2 3 0 [0,1,2,3,4,5,7]))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 14771 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16353 2 0 1 3 [3,4,5,1,0,2,8,6,7])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (DG 0 0))))) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 2) (SB (SW 1754 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl114_ok : checkNarSlice certNarTbl 18909 sl114 = true := rfl

private def sl115 : List NarTree := [
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14775 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (DG 0 0))))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 0 2 0 0 [6,6,2,1,8,3,5])))) (DR 7)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 14777 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)))) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 7 1) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (DL 8)) (DR 7)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 7) (DF 0) (DF 4) (DF 0) (DF 0) (DF 7)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (DF 1))
]
private theorem sl115_ok : checkNarSlice certNarTbl 18911 sl115 = true := rfl

private def sl116 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 14781 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12513 0 1 2 3 [0,1,2,3,4,5,6,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1)))) (DG 0 0))))) (DF 3) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,3,5,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 1) (DF 0) (DF 1)) (SB (SW 487 0 2 0 0 [0,1,3])) (DF 0) (DF 4) (DF 0) (DF 4) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 792 0 2 0 0 [2,1,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl116_ok : checkNarSlice certNarTbl 18913 sl116 = true := rfl

private def sl117 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14787 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))))) (SB (SW 1777 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1744 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0)) (DG 4 0)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1777 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1744 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0)) (DG 3 0)) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3870 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 3870 1 2 3 0 [0,3,4,5,6,7,8]))) (DF 3) (DF 0) (DF 3) (DF 0) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 3))
]
private theorem sl117_ok : checkNarSlice certNarTbl 18914 sl117 = true := rfl

private def sl118 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 14785 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (SB (SW 1772 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 0 2 0 0 [6,6,2,1,8,3,5]))) (DG 1 0)) (DR 7)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 0 3 0 0 [3,3,1,2,5,6,8]))) (DG 2 0)) (DR 4)) (DG 0 0))) (DL 3))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 0) (DF 4) (DF 0) (SB (SW 9579 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 4)) (SB (SW 1474 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 1) (DF 0) (SB (SW 1585 2 3 0 0 [1,3,5,2,8,6]))),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 2015 0 1 2 0 [0,1,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15701 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))))) (SB (SW 344 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl118_ok : checkNarSlice certNarTbl 18915 sl118 = true := rfl

private def sl119 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 17890 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (SB (SW 9581 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (TR (D (BS 0 (BP 0 (DR 0) (DG 0 0)) (BP 0 (DR 0) (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0))))))) (SB (SW 1585 0 2 0 0 [6,2,1,8,3,5])) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15627 0 2 1 3 [1,0,2,3,4,5,6,8,7]))))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (SB (SW 4634 0 2 3 0 [0,1,2,4,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15898 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (SB (SW 1770 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl119_ok : checkNarSlice certNarTbl 18917 sl119 = true := rfl

private def sl120 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16279 3 0 2 1 [6,8,7,2,1,0,5,3,4])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17076 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1002 0 2 0 0 [6,6,1,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16349 2 0 1 3 [3,4,5,1,0,2,8,6,7])))))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (DG 4 1))) (DG 0 0))))) (DF 0) (DF 0) (SB (SW 4636 0 2 3 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl120_ok : checkNarSlice certNarTbl 18920 sl120 = true := rfl

private def sl121 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16328 2 0 1 3 [3,4,5,1,0,2,8,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (DG 4 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1754 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 3 1) (BS 3 (DG 2 0) (BP 3 (DG 4 1) (DN (SW 15974 1 2 3 0 [3,4,5,6,7,8,0,1,2]))))) (DG 1 0))) (DG 0 0))))) (SB (SW 340 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 11461 0 1 2 3 [0,1,2,3])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15701 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1))) (DG 3 1)) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))))) (SB (SW 344 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl121_ok : checkNarSlice certNarTbl 18923 sl121 = true := rfl

private def sl122 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 16036 1 2 3 0 [3,4,5,6,7,8,0,1,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (SB (SW 340 1 2 0 0 [0,3,1])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5100 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0)) (SB (SW 1571 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8]))) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 2 3 0 0 [3,3,5,6,4,8,7]))),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15859 0 2 3 1 [1,2,0,3,5,4,6,8,7])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 0 2 0 0 [6,2,1,8,5]))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DR 7)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 2316 3 1 0 0 [5,7,6,4,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (SB (SW 2316 3 1 2 0 [2,7,8,0,3])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl122_ok : checkNarSlice certNarTbl 18926 sl122 = true := rfl

private def sl123 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15895 0 2 1 3 [1,0,2,3,4,5,6,8,7]))))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (SB (SW 9593 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15898 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1)))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 2) (SB (SW 1770 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16279 3 0 2 1 [6,8,7,2,1,0,5,3,4])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl123_ok : checkNarSlice certNarTbl 18928 sl123 = true := rfl

private def sl124 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17076 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1002 0 2 0 0 [6,6,1,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17548 0 2 3 1 [1,2,0,3,5,4,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15834 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17241 0 2 3 1 [1,2,0,3,5,4,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 2 3 0 0 [1,3,5,2,8])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1782 2 0 0 0 [8,8,5,3,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 3 0 0 0 [5,5,8,6,3,2,1])) (DF 1) (DF 1) (DF 1))
]
private theorem sl124_ok : checkNarSlice certNarTbl 18931 sl124 = true := rfl

private def sl125 : List NarTree := [
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17557 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15836 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17333 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1337 2 3 0 0 [1,1,3,5,2,8])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1782 2 0 0 0 [8,8,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 1) (DF 1) (DF 1))
]
private theorem sl125_ok : checkNarSlice certNarTbl 18933 sl125 = true := rfl

private def sl126 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17740 0 2 3 1 [1,2,0,3,5,4,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15833 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (BS 2 (DG 4 1) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 2497 1 0 2 0 [7,6,2,8,3])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 769 0 2 0 0 [6,1,8,5])) (DG 1 1)) (DG 1 0)) (DR 7)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2497 1 0 3 0 [4,3,1,5,6])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 769 0 3 0 0 [3,2,5,8])) (DG 2 1)) (DG 2 0)) (DR 4)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 1902 2 3 0 0 [1,1,3,5,2,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (DG 3 0)) (BS 2 (DG 1 0) (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 16450 2 1 3 0 [5,6,3,4,8,7,1,0,2]))) (DG 2 0))))) (DG 0 0))))) (SB (SW 213 3 2 0 0 [2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl126_ok : checkNarSlice certNarTbl 18934 sl126 = true := rfl

private def sl127 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16349 2 0 1 3 [3,4,5,1,0,2,8,6,7])))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (DG 4 1))) (DG 0 0))))) (DF 0) (DF 0) (SB (SW 4636 0 2 3 0 [0,1,2,3,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16353 2 0 1 3 [3,4,5,1,0,2,8,6,7])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (BS 2 (DG 1 0) (DG 4 1))) (DG 0 0))))) (DF 0) (DF 0) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1754 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 3 0) (DG 1 0)) (BS 2 (BP 2 (DG 3 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 16575 2 1 3 0 [5,6,3,4,8,7,1,0,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0)) (SB (SW 1772 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 2 3 0 0 [3,5,6,4,8,7])))
]
private theorem sl127_ok : checkNarSlice certNarTbl 18936 sl127 = true := rfl

private def sl128 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16040 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (BS 2 (DG 3 0) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1744 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0)) (DG 4 0)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1744 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0)) (DG 3 0)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17241 0 2 3 1 [1,2,0,3,5,4,6,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1782 2 0 0 0 [8,8,5,3,6,1,2])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 3 0 0 0 [5,5,8,6,3,2,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0))
]
private theorem sl128_ok : checkNarSlice certNarTbl 18939 sl128 = true := rfl

private def sl129 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17333 0 2 1 3 [1,0,2,3,4,5,6,8,7])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 0) (DF 0) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1782 2 0 0 0 [8,8,5,3,6,1,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 4 1) (DN (SW 15559 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 4 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 3060 1 3 0 0 [5,3,4,2,6,1]))) (DG 4 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (SB (SW 3125 1 0 2 0 [8,4,2,3,7,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 6)) (SB (SW 2796 2 1 3 0 [1,5,6,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 2801 2 3 0 0 [3,6,4,8,7,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl129_ok : checkNarSlice certNarTbl 18941 sl129 = true := rfl

private def sl130 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15560 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 1054 0 1 0 0 [4,1,0,5,2]))) (DG 3 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (SB (SW 3136 0 1 2 0 [7,0,1,3,2,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 3136 3 0 2 0 [3,7,8,0,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 3136 1 3 2 0 [0,3,2,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 3 (FR 1 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15561 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 1054 1 3 0 0 [4,2,3,5,8]))) (DG 3 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (SB (SW 3136 1 3 2 0 [0,3,2,6,8,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 3341 3 0 2 0 [7,6,8,0,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 1295 1 2 0 0 [7,7,3,2,4,5])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 5))
]
private theorem sl130_ok : checkNarSlice certNarTbl 18943 sl130 = true := rfl

private def sl131 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 4 1) (DN (SW 15403 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 4 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 8013 1 0 2 0 [8,4,2,3,7,0,1,5,6])) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 9177 1 0 2 0 [8,4,2,3,7,0,1,5,6]))) (SB (SW 8013 1 3 0 0 [5,3,4,2,6,8,7,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9177 1 3 0 0 [5,3,4,2,6,8,7,0,1]))) (SB (SW 8013 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9177 1 2 3 0 [0,2,3,4,1,5,6,8,7]))) (SB (SW 8017 0 2 3 0 [2,0,1,3,5,6,4,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9181 0 2 3 0 [2,0,1,3,5,6,4,7,8]))),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15616 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl131_ok : checkNarSlice certNarTbl 18945 sl131 = true := rfl

private def sl132 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15617 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1579 0 1 0 0 [6,2,0,7,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,0,7,3,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 9576 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9596 0 1 3 0 [1,0,2,3,4,5,6,7,8]))) (SB (SW 1466 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 0 3 0 0 [3,0,2,5,6,7]))) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 1 3 0 0 [0,3,5,2,7,6]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15619 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 2542 0 2 1 0 [6,1,8,3,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 2576 0 1 3 0 [1,0,2,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 724 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl132_ok : checkNarSlice certNarTbl 18947 sl132 = true := rfl

private def sl133 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15707 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1579 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 6884 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6884 1 2 3 0 [0,3,4,1,5,6,2,7,8]))) (SB (SW 1466 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1580 1 3 0 0 [5,3,4,6,7,8]))) (SB (SW 1466 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 2 3 0 0 [3,5,6,4,8,7]))),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15711 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 2542 1 2 0 0 [7,3,8,0,2]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 5635 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 724 1 3 0 0 [5,3,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 724 2 3 0 0 [3,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl133_ok : checkNarSlice certNarTbl 18949 sl133 = true := rfl

private def sl134 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15623 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15624 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15625 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 5104 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl134_ok : checkNarSlice certNarTbl 18951 sl134 = true := rfl

private def sl135 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15661 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 4601 0 1 3 0 [1,0,2,4,6,7,8])) (DG 2 1)))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15629 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15633 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl135_ok : checkNarSlice certNarTbl 18954 sl135 = true := rfl

private def sl136 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15634 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15635 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4932 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 1754 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15636 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1754 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl136_ok : checkNarSlice certNarTbl 18957 sl136 = true := rfl

private def sl137 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15639 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 8103 0 1 2 0 [6,2,0,1,7,3,5,4,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,0,7,3,5]))))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1466 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15640 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 9547 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl137_ok : checkNarSlice certNarTbl 18960 sl137 = true := rfl

private def sl138 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15641 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 1 2 0 0 [7,7,4,3,8,5,6]))))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 4933 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15642 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 0 2 0 0 [6,6,2,1,8,3,5]))))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15643 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 8 0)))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl138_ok : checkNarSlice certNarTbl 18962 sl138 = true := rfl

private def sl139 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15644 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 8))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 724 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15952 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 8))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 4934 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15953 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 8))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl139_ok : checkNarSlice certNarTbl 18965 sl139 = true := rfl

private def sl140 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 6) (DN (SW 15649 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 7067 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 7067 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 15651 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (SB (SW 7538 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15652 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7538 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl140_ok : checkNarSlice certNarTbl 18968 sl140 = true := rfl

private def sl141 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15656 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (SB (SW 792 0 2 0 0 [2,1,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DR 6) (DN (SW 15662 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1770 0 1 0 0 [4,4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 15663 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 4068 0 1 2 0 [6,0,1,2,3,4,5])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1770 0 1 0 0 [4,4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl141_ok : checkNarSlice certNarTbl 18971 sl141 = true := rfl

private def sl142 : List NarTree := [
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15666 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 730 0 2 0 0 [6,1,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 730 1 3 0 0 [4,2,5,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15669 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 9596 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9538 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1579 0 1 0 0 [6,1,0,7,3,4])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1551 0 1 0 0 [6,1,0,7,3,4]))) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1466 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 0 2 0 0 [3,0,1,4,6,7]))) (SB (SW 1466 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 1 2 0 0 [0,3,4,1,7,6])))
]
private theorem sl142_ok : checkNarSlice certNarTbl 18974 sl142 = true := rfl

private def sl143 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15670 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1580 0 2 0 0 [6,2,1,8,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 0 2 0 0 [6,6,2,1,8,3,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1580 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 0 3 0 0 [3,3,1,2,5,6,8]))) (DG 2 0))) (DG 0 0))) (DL 3))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 9577 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9597 0 2 3 0 [0,1,2,3,4,5,6,8,7]))) (SB (SW 1474 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 2 3 0 0 [1,3,5,2,8,6])))
]
private theorem sl143_ok : checkNarSlice certNarTbl 18976 sl143 = true := rfl

private def sl144 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 6) (DN (SW 16033 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1579 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DR 6) (DN (SW 1551 0 1 0 0 [4,1,0,5,2,3]))) (DG 6 1))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 6884 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 6884 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1466 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 0 2 0 0 [2,0,1,3,4,5]))) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1580 1 2 0 0 [0,2,3,1,5,4]))),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DR 6) (DN (SW 15671 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DR 6) (DN (SW 1551 0 1 0 0 [4,1,0,5,2,3]))))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl144_ok : checkNarSlice certNarTbl 18977 sl144 = true := rfl

private def sl145 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16021 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1580 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1580 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0))) (BP 0 (DR 0) (DG 1 0)))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 6890 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 6890 1 2 3 0 [0,3,4,1,5,6,2,7,8]))) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 2 3 0 0 [3,5,6,4,8,7]))),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DR 6) (DN (SW 12215 0 1 2 3 [0,1,2,3,4,5,6,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DR 6) (DG 8 0)))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl145_ok : checkNarSlice certNarTbl 18979 sl145 = true := rfl

private def sl146 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15672 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 8016 0 1 2 0 [8,2,0,1,3,5,4,6,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9180 0 1 2 0 [8,2,0,1,3,5,4,6,7]))) (SB (SW 8014 0 3 1 0 [6,1,2,0,7,8,3,5,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9178 0 3 1 0 [6,1,2,0,7,8,3,5,4]))) (SB (SW 8012 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9176 0 2 3 0 [3,0,1,2,4,6,7,5,8]))) (SB (SW 8015 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9179 1 2 3 0 [0,3,4,5,1,6,7,2,8]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15673 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 8013 0 1 2 0 [7,2,0,1,8,3,4,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9177 0 1 2 0 [7,2,0,1,8,3,4,5,6]))) (SB (SW 8013 0 3 1 0 [5,1,2,0,6,7,8,3,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9177 0 3 1 0 [5,1,2,0,6,7,8,3,4]))) (SB (SW 8013 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9177 0 2 3 0 [3,0,1,2,4,5,6,7,8]))) (SB (SW 8017 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9181 1 2 3 0 [0,3,4,1,5,6,2,8,7])))
]
private theorem sl146_ok : checkNarSlice certNarTbl 18981 sl146 = true := rfl

private def sl147 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15680 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7783 0 1 2 0 [8,2,0,1,3,5,4,6,7]))) (DG 1 0))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3124 0 1 3 0 [6,1,0,2,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 3123 0 2 3 0 [3,0,1,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 722 1 3 0 0 [0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15681 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5499 0 2 1 0 [7,2,1,0,8,6,3,5]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (SB (SW 722 0 3 0 0 [6,1,2,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 3123 0 2 3 0 [3,0,1,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 722 1 3 0 0 [0,3,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl147_ok : checkNarSlice certNarTbl 18983 sl147 = true := rfl

private def sl148 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15682 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5499 0 1 2 0 [7,2,0,1,8,3,5,6]))) (DG 1 0))) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (SB (SW 3124 0 1 3 0 [5,1,0,2,4,7])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 722 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 8)) (SB (SW 722 2 3 0 0 [1,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15683 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 5498 0 1 2 0 [6,2,0,1,7,3,8,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 722 0 3 0 0 [5,1,2,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 722 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 3747 3 1 2 0 [2,6,7,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl148_ok : checkNarSlice certNarTbl 18985 sl148 = true := rfl

private def sl149 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15684 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7781 0 1 2 0 [6,2,0,1,7,4,3,8,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 4957 3 0 1 0 [5,8,6,7,2,1,0,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 4290 2 3 0 0 [3,5,7,6,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 7696 3 1 2 0 [2,6,7,8,0,4,3,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15688 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3061 0 1 2 0 [8,2,0,1,5,7]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 4276 0 1 3 0 [6,1,0,2,4,5,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 7)) (SB (SW 2801 3 0 2 0 [5,8,3,0,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 3125 1 2 3 0 [0,3,4,5,1,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl149_ok : checkNarSlice certNarTbl 18987 sl149 = true := rfl

private def sl150 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15689 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 3060 0 2 1 0 [7,2,1,0,8,5]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3341 0 1 3 0 [1,0,2,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 2801 3 0 2 0 [5,7,3,0,1,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 3125 1 2 3 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15690 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 0 1 0 0 [7,2,0,8,5]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 2796 3 0 1 0 [6,7,8,1,0,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 3125 0 2 3 0 [3,0,1,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 3125 1 2 3 0 [0,3,4,5,1,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl150_ok : checkNarSlice certNarTbl 18989 sl150 = true := rfl

private def sl151 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15691 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,0,7,5]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3341 0 1 3 0 [1,0,2,4,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 3125 0 2 3 0 [3,0,1,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 3125 1 2 3 0 [0,3,4,5,1,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15692 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 7883 0 1 2 0 [6,2,0,1,7,3,4,8,5]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3341 0 1 3 0 [1,0,2,4,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 3125 0 2 3 0 [3,0,1,2,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (SB (SW 2801 3 1 2 0 [2,7,0,3,4,1])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl151_ok : checkNarSlice certNarTbl 18991 sl151 = true := rfl

private def sl152 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15693 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,0,7,4]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3136 1 0 3 0 [5,3,4,1,2,6])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 3341 0 2 3 0 [0,1,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 1295 1 3 0 0 [0,0,3,4,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15694 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [7,4,3,8,6]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 6885 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 1295 1 3 0 0 [5,5,3,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 1295 2 3 0 0 [3,3,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl152_ok : checkNarSlice certNarTbl 18993 sl152 = true := rfl

private def sl153 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15695 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 0 1 0 0 [6,2,0,7,4]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3341 0 1 3 0 [1,0,2,3,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 4291 2 3 0 0 [3,5,7,6,1,2,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 8030 1 2 3 0 [0,3,4,1,5,2,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15675 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15700 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 7067 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl153_ok : checkNarSlice certNarTbl 18995 sl153 = true := rfl

private def sl154 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15703 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15676 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4068 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 2) (SB (SW 1770 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl154_ok : checkNarSlice certNarTbl 18998 sl154 = true := rfl

private def sl155 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15678 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1571 0 1 0 0 [6,2,0,7,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,0,7,3,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 9578 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 9602 0 1 3 0 [1,0,2,3,4,5,6,7,8]))) (SB (SW 1466 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 0 3 0 0 [3,3,0,2,5,6,7]))) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 1 3 0 0 [0,0,3,5,2,7,6])))
]
private theorem sl155_ok : checkNarSlice certNarTbl 19000 sl155 = true := rfl

private def sl156 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15707 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1571 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1551 1 2 0 0 [7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 5034 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 5034 1 2 3 0 [0,3,4,5,6,2,7,8]))) (SB (SW 1466 1 3 0 0 [5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8]))) (SB (SW 1466 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 2 3 0 0 [3,3,5,6,4,8,7]))),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15708 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 614 0 2 0 0 [6,6,1,8]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (SB (SW 2577 0 1 3 0 [1,0,2,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8)) (SB (SW 724 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl156_ok : checkNarSlice certNarTbl 19001 sl156 = true := rfl

private def sl157 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15711 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 614 1 2 0 0 [7,7,3,8]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 3856 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 724 1 3 0 0 [5,3,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6)) (SB (SW 724 2 3 0 0 [3,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15785 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1054 1 2 0 0 [7,3,2,8,5]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 3) (DF 3) (DF 3)) (SB (SW 8029 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6)) (SB (SW 1295 1 3 0 0 [4,4,2,3,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5)) (SB (SW 1295 2 3 0 0 [2,2,4,5,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl157_ok : checkNarSlice certNarTbl 19003 sl157 = true := rfl

private def sl158 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15795 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2417 0 1 2 0 [8,0,1,5,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7786 0 1 3 0 [6,1,0,2,3,4,5,7,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 3128 0 2 3 0 [3,0,1,2,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15796 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7787 0 1 3 0 [5,1,0,2,3,4,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2472 0 1 2 0 [7,0,1,8,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 722 0 3 0 0 [3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl158_ok : checkNarSlice certNarTbl 19005 sl158 = true := rfl

private def sl159 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15797 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2417 0 1 3 0 [5,0,2,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 5)))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 7784 0 1 2 0 [6,2,0,1,7,3,4,8,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (DL 6))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (SB (SW 722 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 722 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15798 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 7785 0 1 3 0 [4,1,0,2,5,3,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1)) (SB (SW 722 0 2 0 0 [3,0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 2472 0 1 2 0 [7,0,1,8,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 688 2 3 0 0 [1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl159_ok : checkNarSlice certNarTbl 19007 sl159 = true := rfl

private def sl160 : List NarTree := [
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15799 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3311 0 1 2 0 [2,0,1,4,5,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 2774 2 0 3 0 [3,6,5,7,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 2776 2 3 1 0 [1,5,7,2,8,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 0 3 0 0 [5,5,2,7,8])) (DF 1) (DF 1) (DF 1)),
  (FR 2 (FR 0 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15800 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 688 2 3 0 0 [3,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2) (DF 2) (DF 2)) (SB (SW 2776 2 3 1 0 [1,4,6,2,8,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 0 3 0 0 [4,4,2,6,8])) (DF 1) (DF 1) (DF 1))
]
private theorem sl160_ok : checkNarSlice certNarTbl 19009 sl160 = true := rfl

private def sl161 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15813 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6258 0 1 3 0 [1,0,2,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15814 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 5103 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15815 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl161_ok : checkNarSlice certNarTbl 19011 sl161 = true := rfl

private def sl162 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15816 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15817 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 5104 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15818 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1002 0 2 0 0 [6,6,1,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl162_ok : checkNarSlice certNarTbl 19014 sl162 = true := rfl

private def sl163 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 3 1) (DN (SW 15822 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 3 1) (DN (SW 7792 0 1 3 0 [4,1,0,5,2,3,6,7,8]))) (DG 3 0))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1)) (SB (SW 3135 0 1 2 0 [7,0,1,3,2,6])) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6)) (SB (SW 3135 3 0 2 0 [3,7,8,0,1,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 3135 1 3 2 0 [0,3,2,7,8,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 0 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15823 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1002 0 2 0 0 [7,7,1,8,6])) (DF 3) (DF 3) (DF 3)) (SB (SW 2774 2 0 3 0 [2,5,4,6,1,0])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 688 2 3 0 0 [1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1002 1 3 0 0 [5,5,3,6,8])) (DF 1) (DF 1) (DF 1))
]
private theorem sl163_ok : checkNarSlice certNarTbl 19017 sl163 = true := rfl

private def sl164 : List NarTree := [
  (FR 3 (FR 0 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15826 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 5 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 3032 0 1 3 0 [3,0,4,5,6,8])) (DR 5)) (DL 5))) (DG 0 0))) (DL 3)))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 2 3 0 0 [2,4,5,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 688 2 3 0 0 [1,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 5) (DF 5) (DF 5) (DF 5) (SB (SW 1002 0 2 0 0 [6,6,1,8,5])) (DF 5) (DF 5) (DF 5)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15841 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1582 2 1 0 0 [8,6,5,7,3,4])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1582 3 1 0 0 [6,8,7,5,4,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 6889 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 1902 2 3 0 0 [3,3,5,6,4,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl164_ok : checkNarSlice certNarTbl 19019 sl164 = true := rfl

private def sl165 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15844 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3166 2 0 1 0 [8,6,7,2,0,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [6,1,0,7,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2802 2 0 3 0 [4,6,3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2802 2 1 3 0 [1,7,0,3,5,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl165_ok : checkNarSlice certNarTbl 19021 sl165 = true := rfl

private def sl166 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15845 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2547 0 1 2 0 [8,0,1,5,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2544 3 0 1 0 [7,8,6,0,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2800 2 0 3 0 [4,6,7,3,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 3129 1 2 3 0 [0,3,4,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl166_ok : checkNarSlice certNarTbl 19022 sl166 = true := rfl

private def sl167 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15846 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4600 0 1 2 0 [2,0,1,5,6,7,8])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [6,1,0,7,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 3129 0 2 3 0 [3,0,1,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 3129 1 2 3 0 [0,3,4,5,6,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl167_ok : checkNarSlice certNarTbl 19023 sl167 = true := rfl

private def sl168 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15846 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 4600 0 1 2 0 [2,0,1,5,6,7,8])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [6,1,0,7,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2800 2 0 3 0 [4,6,8,3,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2800 2 1 3 0 [1,7,8,0,3,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl168_ok : checkNarSlice certNarTbl 19024 sl168 = true := rfl

private def sl169 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15847 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2544 2 1 0 0 [8,6,7,3,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [5,1,0,6,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2802 2 0 3 0 [4,5,3,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2800 3 1 2 0 [2,7,8,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl169_ok : checkNarSlice certNarTbl 19025 sl169 = true := rfl

private def sl170 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15848 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2546 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2544 3 0 1 0 [6,7,5,0,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2800 2 0 3 0 [4,5,6,3,0,2])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2802 3 1 2 0 [2,8,0,3,4,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl170_ok : checkNarSlice certNarTbl 19026 sl170 = true := rfl

private def sl171 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15849 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2547 0 1 3 0 [5,0,2,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2481 2 0 1 0 [8,5,6,0,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (SB (SW 3129 0 3 2 0 [3,0,2,1,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2800 3 1 2 0 [2,7,8,0,3,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl171_ok : checkNarSlice certNarTbl 19027 sl171 = true := rfl

private def sl172 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15850 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2547 1 0 2 0 [8,3,4,2,7])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [5,1,0,6,4])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 3129 0 2 3 0 [3,0,1,2,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 2802 3 1 2 0 [2,8,0,3,4,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl172_ok : checkNarSlice certNarTbl 19028 sl172 = true := rfl

private def sl173 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15851 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2546 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2481 3 0 1 0 [6,7,4,0,5])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 3129 0 2 3 0 [3,0,1,2,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 5)) (SB (SW 3765 2 1 3 0 [1,5,6,0,3,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl173_ok : checkNarSlice certNarTbl 19029 sl173 = true := rfl

private def sl174 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15852 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 3166 2 0 1 0 [8,5,6,2,0,4])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [5,1,0,6,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2797 2 0 3 0 [3,5,7,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 8032 1 2 3 0 [0,3,4,1,6,5,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl174_ok : checkNarSlice certNarTbl 19030 sl174 = true := rfl

private def sl175 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15853 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2544 2 0 1 0 [8,5,7,0,4])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2544 3 0 1 0 [6,7,5,0,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 3764 2 0 3 0 [3,5,6,0,2,4,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 1902 2 3 0 0 [1,1,5,6,2,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl175_ok : checkNarSlice certNarTbl 19031 sl175 = true := rfl

private def sl176 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15854 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 5664 2 1 0 0 [8,6,5,4,7,1,0,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [4,1,0,5,3])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 2797 2 0 3 0 [3,4,6,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 8036 1 2 3 0 [0,3,1,5,4,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl176_ok : checkNarSlice certNarTbl 19032 sl176 = true := rfl

private def sl177 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15855 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2547 0 1 3 0 [4,0,2,3,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1479 2 0 0 0 [8,5,4,6,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2)) (SB (SW 2797 2 0 3 0 [3,4,5,0,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 1902 2 3 0 0 [1,1,4,5,2,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl177_ok : checkNarSlice certNarTbl 19033 sl177 = true := rfl

private def sl178 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15856 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2546 0 1 2 0 [6,0,1,7,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 2546 0 1 3 0 [3,0,2,4,8])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 4628 0 2 3 0 [0,1,2,3,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 1902 2 3 0 0 [1,1,3,5,2,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl178_ok : checkNarSlice certNarTbl 19034 sl178 = true := rfl

private def sl179 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15856 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1582 2 0 0 0 [8,5,3,6,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1479 3 0 0 0 [5,8,6,3,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 4627 0 2 3 0 [0,1,2,3,4,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 1902 2 3 0 0 [1,1,3,5,2,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl179_ok : checkNarSlice certNarTbl 19035 sl179 = true := rfl

private def sl180 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15878 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 1)) (DG 7 1)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 7) (DF 6) (DF 6) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2546 0 1 2 0 [7,0,1,8,6])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [4,1,0,5,3])) (DR 6)) (DG 7 1))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 7) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6))) (DF 1) (DF 1) (DF 1)) (SB (SW 1295 0 2 0 0 [2,2,0,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 1295 1 2 0 0 [0,0,2,3,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15879 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [4,1,0,5,3])) (DG 6 0)) (DG 6 1))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 6508 2 0 1 0 [8,4,5,6,1,0,7,3,2])) (DF 6) (DF 6) (DF 6)) (SB (SW 1295 0 2 0 0 [2,2,0,1,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 1295 1 2 0 0 [0,0,2,3,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl180_ok : checkNarSlice certNarTbl 19036 sl180 = true := rfl

private def sl181 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15882 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2544 2 0 1 0 [8,4,7,0,3])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 7) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 3) (DF 3) (DF 3)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [4,1,0,5,2])) (DG 3 1)) (DG 3 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 3) (DF 3) (DF 3) (DF 3) (DF 6) (DF 3) (DF 3) (DF 3))) (DF 1) (DF 1) (DF 1)) (SB (SW 3764 3 0 2 0 [3,7,8,0,1,2,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 6894 2 1 3 0 [1,4,5,6,0,2,3,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl181_ok : checkNarSlice certNarTbl 19038 sl181 = true := rfl

private def sl182 : List NarTree := [
  (FR 1 (FR 0 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15883 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1582 3 1 0 0 [5,8,7,4,3,2])) (DG 3 1)) (DG 3 0))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 3) (DF 3) (DF 3) (TR (FR 2 (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1582 2 1 0 0 [8,5,4,7,2,3])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 3) (DF 3) (DF 3)) (SB (SW 8031 1 2 3 0 [0,2,3,1,4,5,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (SB (SW 3764 3 0 2 0 [3,6,8,0,1,2,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2))
]
private theorem sl182_ok : checkNarSlice certNarTbl 19039 sl182 = true := rfl

private def sl183 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 15887 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 5 1)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 2546 0 1 2 0 [6,0,1,7,5])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 5) (DF 5) (DF 5)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1054 0 1 0 0 [3,1,0,4,2])) (DR 5)) (DG 6 1))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 6) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5) (DF 5))) (DF 1) (DF 1) (DF 1)) (SB (SW 2799 2 0 3 0 [2,3,5,0,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (SB (SW 8034 1 2 3 0 [0,2,1,4,3,5,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15926 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15941 0 1 3 2 [0,2,1,3,5,4,6,7,8]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6258 0 1 3 0 [1,0,2,4,5,6,7,8])) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl183_ok : checkNarSlice certNarTbl 19040 sl183 = true := rfl

private def sl184 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15927 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 15995 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 15929 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 1551 0 1 0 0 [6,2,0,7,3,5])) (DR 8)))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 9578 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1)) (SB (SW 1466 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl184_ok : checkNarSlice certNarTbl 19042 sl184 = true := rfl

private def sl185 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 15930 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 8))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2577 0 1 3 0 [1,0,2,4,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1)) (SB (SW 724 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15941 0 1 3 2 [0,2,1,3,5,4,6,7,8])))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 0 3 0 0 [1,2,8]))))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl185_ok : checkNarSlice certNarTbl 19044 sl185 = true := rfl

private def sl186 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15995 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 4601 0 1 3 0 [1,0,2,4,6,7,8])) (DG 2 1)))) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15932 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15934 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 3816 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3))
]
private theorem sl186_ok : checkNarSlice certNarTbl 19046 sl186 = true := rfl

private def sl187 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 15936 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15937 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (SB (SW 6258 0 1 2 0 [2,0,1,5,4,6,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15938 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1770 0 1 0 0 [6,6,2,0,7,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl187_ok : checkNarSlice certNarTbl 19049 sl187 = true := rfl

private def sl188 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15939 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4932 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 1754 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 15940 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 1754 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15945 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 15954 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 9593 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 8) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl188_ok : checkNarSlice certNarTbl 19052 sl188 = true := rfl

private def sl189 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15954 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15946 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 9547 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15947 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1551 0 1 0 0 [6,2,0,7,3,5]))))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1466 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl189_ok : checkNarSlice certNarTbl 19055 sl189 = true := rfl

private def sl190 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15948 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 1 2 0 0 [7,7,4,3,8,5,6]))))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 4075 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 15949 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 0 2 0 0 [6,6,2,1,8,3,5]))))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15950 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 8 0)))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl190_ok : checkNarSlice certNarTbl 19058 sl190 = true := rfl

private def sl191 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15951 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 8))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 724 0 3 0 0 [3,0,2,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (SB (SW 724 1 3 0 0 [0,3,5,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15952 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 8))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (SB (SW 4934 1 2 3 0 [0,3,4,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 0 (FR 2 (FR 1 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15953 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (DL 8))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl191_ok : checkNarSlice certNarTbl 19061 sl191 = true := rfl

private def sl192 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 15972 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 15973 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 6) (DF 6) (SB (SW 7067 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 15978 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (SB (SW 5462 0 1 2 0 [6,0,1,7,3,8,4,5])) (DF 6) (DF 6) (SB (SW 5462 0 1 2 0 [6,0,1,7,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl192_ok : checkNarSlice certNarTbl 19064 sl192 = true := rfl

private def sl193 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15975 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7538 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 15976 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (SB (SW 7538 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 15977 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7538 0 1 2 0 [6,0,1,7,2,3,8,4,5])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl193_ok : checkNarSlice certNarTbl 19067 sl193 = true := rfl

private def sl194 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15991 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 2) (SB (SW 792 0 2 0 0 [2,1,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15992 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 3866 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 792 1 2 0 0 [4,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)),
  (FR 3 (FR 0 (FR 2 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15993 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 730 0 2 0 0 [6,1,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))
]
private theorem sl194_ok : checkNarSlice certNarTbl 19070 sl194 = true := rfl

private def sl195 : List NarTree := [
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 15994 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4)) (DF 2) (SB (SW 792 0 2 0 0 [2,1,3,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 15999 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1770 0 1 0 0 [4,4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 16000 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 4068 0 1 2 0 [6,0,1,2,3,4,5])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1770 0 1 0 0 [4,4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl195_ok : checkNarSlice certNarTbl 19073 sl195 = true := rfl

private def sl196 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 16001 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (SB (SW 4068 0 1 2 0 [6,0,1,2,3,4,5])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1770 0 1 0 0 [4,4,1,0,5,2,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 5) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 2 (FR 3 (FR 0 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16004 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2)) (DF 3) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)) (DF 2) (SB (SW 730 0 2 0 0 [6,1,8,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 730 1 3 0 0 [4,2,5,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl196_ok : checkNarSlice certNarTbl 19076 sl196 = true := rfl

private def sl197 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 16013 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1571 0 1 0 0 [6,2,0,7,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1551 0 1 0 0 [6,2,0,7,3,5])) (DR 8)) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 8) (SB (SW 9602 0 1 3 0 [1,0,2,3,4,5,6,7,8])) (DF 1) (DF 1) (DF 1)) (SB (SW 1466 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 0 3 0 0 [3,3,0,2,5,6,7]))) (SB (SW 1466 1 3 0 0 [0,3,5,2,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 1 3 0 0 [0,0,3,5,2,7,6])))
]
private theorem sl197_ok : checkNarSlice certNarTbl 19078 sl197 = true := rfl

private def sl198 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16015 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 9602 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9549 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1571 0 1 0 0 [6,1,0,7,3,4])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1551 0 1 0 0 [6,1,0,7,3,4]))) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1466 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 0 2 0 0 [3,3,0,1,4,6,7]))) (SB (SW 1466 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 1 2 0 0 [0,0,3,4,1,7,6])))
]
private theorem sl198_ok : checkNarSlice certNarTbl 19079 sl198 = true := rfl

private def sl199 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16021 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1772 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8]))) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 2 3 0 0 [3,5,6,4,8,7])))
]
private theorem sl199_ok : checkNarSlice certNarTbl 19080 sl199 = true := rfl

private def sl200 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16016 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1772 0 2 0 0 [6,6,2,1,8,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 0 2 0 0 [6,6,2,1,8,3,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 0 3 0 0 [3,3,1,2,5,6,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 0 3 0 0 [3,3,1,2,5,6,8]))) (DG 2 0))) (DG 0 0))) (DL 3))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 9579 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9605 0 2 3 0 [0,1,2,3,4,5,6,8,7]))) (SB (SW 1474 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 2 3 0 0 [1,3,5,2,8,6]))),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16017 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 8) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 1551 0 1 0 0 [4,1,0,5,2,3]))))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 7)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 6))
]
private theorem sl200_ok : checkNarSlice certNarTbl 19081 sl200 = true := rfl

private def sl201 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 16033 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1571 0 1 0 0 [4,1,0,5,2,3])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1551 0 1 0 0 [4,1,0,5,2,3]))) (DL 6))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 5034 0 1 2 0 [6,0,1,2,3,8,4,5])) (DF 6) (DF 6) (SB (SW 5034 0 1 2 0 [6,0,1,2,3,8,4,5])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1466 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 0 2 0 0 [2,2,0,1,3,4,5]))) (SB (SW 1466 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1772 1 2 0 0 [0,0,2,3,1,5,4]))),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DN (SW 16041 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 6 1) (BP 3 (DG 6 0) (DG 8 0)))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 7) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (DF 6) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1))
]
private theorem sl201_ok : checkNarSlice certNarTbl 19083 sl201 = true := rfl

private def sl202 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16115 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1479 2 1 0 0 [8,5,4,7,1,2])) (DG 1 1)) (DG 1 0))) (DG 0 0))) (BP 0 (DR 6) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 3) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1479 3 1 0 0 [5,8,7,4,2,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (BP 0 (DR 3) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 8033 1 2 3 0 [0,1,2,4,3,5,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 3)) (SB (SW 2799 2 0 3 0 [1,3,5,0,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 1)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16261 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 3161 1 2 0 0 [7,8,5,3,0,1])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 3161 1 3 0 0 [4,5,8,6,0,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl202_ok : checkNarSlice certNarTbl 19085 sl202 = true := rfl

private def sl203 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16265 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (SB (SW 6257 1 2 0 0 [5,4,3,7,8,6,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16266 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16297 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl203_ok : checkNarSlice certNarTbl 19087 sl203 = true := rfl

private def sl204 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16301 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,7,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 16309 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 6) (SB (SW 5294 2 1 0 0 [8,5,4,7,3,2,1,0])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16386 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))))) (DF 2) (SB (SW 6260 1 0 2 0 [5,3,4,0,2,1,6,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl204_ok : checkNarSlice certNarTbl 19090 sl204 = true := rfl

private def sl205 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16387 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16193 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 9539 1 0 2 0 [5,3,4,0,2,1,7,6,8]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16395 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 1 0 0 0 [7,7,5,3,6,0,2]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl205_ok : checkNarSlice certNarTbl 19093 sl205 = true := rfl

private def sl206 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16398 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 1 2 0 0 [7,7,4,3,8,5,6]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16400 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16401 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl206_ok : checkNarSlice certNarTbl 19096 sl206 = true := rfl

private def sl207 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16402 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 6) (DN (SW 16194 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))))) (DG 0 0))))) (SB (SW 3816 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (SB (SW 3816 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 16411 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0))))) (DF 6) (SB (SW 4074 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl207_ok : checkNarSlice certNarTbl 19099 sl207 = true := rfl

private def sl208 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16413 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 4074 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16419 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 2) (SB (SW 792 1 2 0 0 [5,4,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16421 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 792 1 2 0 0 [4,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl208_ok : checkNarSlice certNarTbl 19102 sl208 = true := rfl

private def sl209 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 16425 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 5314 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1754 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16442 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 9540 1 0 3 0 [4,3,5,0,1,2,7,6,8]))) (DG 2 0))) (DG 0 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (TR (FR 2 (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1596 1 0 0 0 [7,7,5,3,6,0,2]))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl209_ok : checkNarSlice certNarTbl 19105 sl209 = true := rfl

private def sl210 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16443 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16195 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1560 0 2 0 0 [6,2,1,8,3,5]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 3) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1560 0 3 0 0 [3,1,2,5,6,8]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl210_ok : checkNarSlice certNarTbl 19107 sl210 = true := rfl

private def sl211 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DR 6) (DN (SW 16448 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DR 6) (DN (SW 1596 1 0 0 0 [5,5,3,2,4,0,1]))) (DG 6 1))) (DG 0 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 4933 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (SB (SW 4933 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16270 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 6259 1 2 0 0 [5,4,3,7,8,6,0,1])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16278 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 3161 1 2 0 0 [7,8,5,3,0,1])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 3161 1 3 0 0 [4,5,8,6,0,2])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl211_ok : checkNarSlice certNarTbl 19109 sl211 = true := rfl

private def sl212 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16296 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 16304 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 6259 1 2 0 0 [5,4,3,7,8,6,0,1])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16304 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 471 1 0 0 0 [5,3,2])) (DG 1 1)) (DG 1 0))) (DG 0 0)))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16297 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl212_ok : checkNarSlice certNarTbl 19112 sl212 = true := rfl

private def sl213 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16298 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6260 1 0 3 0 [4,3,5,0,1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16299 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16300 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 2) (SB (SW 6259 1 2 0 0 [5,4,3,7,8,6,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl213_ok : checkNarSlice certNarTbl 19115 sl213 = true := rfl

private def sl214 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16301 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,7,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16302 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1002 1 2 0 0 [7,7,3,8,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 2 (FR 3 (FR 1 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16303 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 3161 1 2 0 0 [7,8,5,3,0,1])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 356 0 3 0 0 [3,2,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl214_ok : checkNarSlice certNarTbl 19118 sl214 = true := rfl

private def sl215 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16308 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 5294 2 1 0 0 [8,5,4,7,3,2,1,0])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 16309 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0))) (DG 0 0))))) (DF 6) (SB (SW 5294 2 1 0 0 [8,5,4,7,3,2,1,0])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1754 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16377 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16389 0 1 3 2 [0,2,1,3,5,4,6,7,8]))))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 6260 1 0 3 0 [4,3,5,0,1,2,6,8])) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl215_ok : checkNarSlice certNarTbl 19121 sl215 = true := rfl

private def sl216 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16378 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 16422 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 1 3 0 0 [4,5,7,8])) (DF 1)) (DF 2) (SB (SW 1754 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 16380 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 1596 1 0 0 0 [7,7,5,3,6,0,2])) (DR 8)))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 16381 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl216_ok : checkNarSlice certNarTbl 19124 sl216 = true := rfl

private def sl217 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16389 0 1 3 2 [0,2,1,3,5,4,6,7,8])))) (DG 1 1)))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 471 1 0 0 0 [4,3,1]))))) (DG 0 0)))))) (DF 1)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16422 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 471 1 0 0 0 [4,3,1])) (DG 2 1)))) (DG 0 0)))))) (DF 1)) (DF 2) (SB (SW 1754 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16384 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl217_ok : checkNarSlice certNarTbl 19127 sl217 = true := rfl

private def sl218 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 16385 0 1 2 3 [0,1,2,3,4,5,6,7,8]))))))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16386 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))))) (DF 2) (SB (SW 6260 1 0 2 0 [5,3,4,0,2,1,6,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16387 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1754 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 16388 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)))))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1754 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl218_ok : checkNarSlice certNarTbl 19130 sl218 = true := rfl

private def sl219 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16394 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 16403 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))))) (SB (SW 4636 1 0 2 0 [5,3,4,0,2,1,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16403 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16396 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 9554 1 0 2 0 [5,3,4,0,2,1,7,6,8]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl219_ok : checkNarSlice certNarTbl 19134 sl219 = true := rfl

private def sl220 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16397 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 1 0 0 0 [7,7,5,3,6,0,2]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16399 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1596 1 2 0 0 [7,7,4,3,8,5,6]))))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16400 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl220_ok : checkNarSlice certNarTbl 19137 sl220 = true := rfl

private def sl221 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16401 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16402 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 16408 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))))) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (SB (SW 3816 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl221_ok : checkNarSlice certNarTbl 19140 sl221 = true := rfl

private def sl222 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16410 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1))))) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 4074 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 6 1) (BP 3 (DN (SW 16411 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)))))) (DG 0 0))))) (DF 6) (SB (SW 4074 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16412 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DL 6))))) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 4074 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl222_ok : checkNarSlice certNarTbl 19143 sl222 = true := rfl

private def sl223 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16419 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 2) (SB (SW 792 1 2 0 0 [5,4,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1754 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16420 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 1) (SB (SW 1129 3 0 0 0 [5,8,6,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 356 0 2 0 0 [6,1,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 16421 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)))) (DG 0 0))))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 792 1 2 0 0 [4,3,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 792 1 3 0 0 [3,4,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl223_ok : checkNarSlice certNarTbl 19146 sl223 = true := rfl

private def sl224 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 16426 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)))) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 5314 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1754 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 16428 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)))) (DG 0 0))))) (DF 6) (SB (SW 5314 1 0 2 0 [7,2,3,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1754 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 16441 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (BS 3 (DG 8 1) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (DL 6) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DN (SW 1596 1 0 0 0 [7,7,5,3,6,0,2])) (DR 8)) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl224_ok : checkNarSlice certNarTbl 19149 sl224 = true := rfl

private def sl225 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16444 0 1 3 2 [0,2,1,3,5,4,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 6251 1 0 2 0 [5,3,4,0,1,7,6,8]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (DL 6) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1596 1 0 0 0 [7,7,4,3,6,0,1]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16445 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0)))))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (DG 1 0)) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl225_ok : checkNarSlice certNarTbl 19152 sl225 = true := rfl

private def sl226 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 16449 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DL 6))) (DG 1 0))) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (DL 4) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1596 1 0 0 0 [5,5,3,2,4,0,1]))) (DL 6))) (DG 0 0)))))) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 6) (DF 6) (DF 6) (SB (SW 4075 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16569 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1594 1 0 0 0 [7,7,5,3,6,0,2]))))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1594 1 3 0 0 [0,0,3,5,2,7,6]))) (DL 2))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl226_ok : checkNarSlice certNarTbl 19154 sl226 = true := rfl

private def sl227 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DG 2 1) (DN (SW 16572 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0)) (DG 1 1)))) (DG 0 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DN (SW 1594 1 0 0 0 [7,7,5,3,6,0,2])) (DG 1 1)))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DR 2) (DN (SW 1594 1 3 0 0 [0,0,3,5,2,7,6]))) (DL 2)) (DR 1)))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 9579 1 0 3 0 [4,3,5,0,1,2,7,6,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl227_ok : checkNarSlice certNarTbl 19156 sl227 = true := rfl

private def sl228 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16573 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 9605 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9557 1 0 2 0 [5,3,4,0,2,1,7,6,8]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 0 0 0 [7,7,4,3,6,0,1]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1772 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1594 1 2 0 0 [0,0,3,4,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1474 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 0 2 0 0 [3,0,1,4,6,7])))
]
private theorem sl228_ok : checkNarSlice certNarTbl 19157 sl228 = true := rfl

private def sl229 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16655 2 1 3 0 [5,6,3,4,8,7,1,0,2]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 1772 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1594 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0))) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1772 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0))) (DG 0 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (SB (SW 4077 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 2 3 0 0 [3,5,6,4,8,7])))
]
private theorem sl229_ok : checkNarSlice certNarTbl 19158 sl229 = true := rfl

private def sl230 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16574 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0))) (DG 0 0))) (DL 0))) (SB (SW 1772 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DN (SW 1594 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)) (DG 2 0))) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1772 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 1594 1 2 0 0 [0,0,3,4,1,7,6])) (DR 2)) (DL 2))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9605 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (DF 2)) (SB (SW 1474 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 0 2 0 0 [3,0,1,4,6,7])))
]
private theorem sl230_ok : checkNarSlice certNarTbl 19159 sl230 = true := rfl

private def sl231 : List NarTree := [
  (FR 1 (FR 2 (FR 0 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16619 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 8104 1 2 0 0 [7,5,4,3,8,6,0,1,2])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DN (SW 1594 1 0 0 0 [7,7,5,3,6,0,2]))))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 8104 1 2 3 0 [0,3,4,5,1,2,7,8,6])) (DF 0) (DF 0) (TR (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (DL 1) (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1594 1 3 0 0 [0,0,3,5,2,7,6]))) (DL 2))))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1474 0 3 0 0 [3,0,2,5,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 4))
]
private theorem sl231_ok : checkNarSlice certNarTbl 19160 sl231 = true := rfl

private def sl232 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16620 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 9597 1 0 2 0 [5,3,4,0,2,1,7,6,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 9541 1 0 2 0 [5,3,4,0,2,1,7,6,8]))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1580 1 0 0 0 [7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1594 1 0 0 0 [7,7,4,3,6,0,1]))) (DG 2 0))) (DG 0 0))) (DL 6))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1580 1 2 0 0 [0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1594 1 2 0 0 [0,0,3,4,1,7,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 1474 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 0 2 0 0 [3,0,1,4,6,7])))
]
private theorem sl232_ok : checkNarSlice certNarTbl 19161 sl232 = true := rfl

private def sl233 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16621 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1585 0 2 0 0 [6,2,1,8,3,5])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (DN (SW 1574 0 2 0 0 [6,2,1,8,3,5]))) (DG 1 0))) (DG 0 0))) (DL 6)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1585 0 3 0 0 [3,1,2,5,6,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 1574 0 3 0 0 [3,1,2,5,6,8]))) (DG 2 0))) (DG 0 0))) (DL 3))) (DF 5) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1585 2 3 0 0 [1,3,5,2,8,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1574 2 3 0 0 [1,3,5,2,8,6]))) (DL 2))) (DL 1))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 9580 0 2 3 0 [0,1,2,3,4,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 9610 0 2 3 0 [0,1,2,3,4,5,6,8,7])))
]
private theorem sl233_ok : checkNarSlice certNarTbl 19162 sl233 = true := rfl

private def sl234 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 16655 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 6 1))) (DG 1 0))) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 1580 1 0 0 0 [5,3,2,4,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1594 1 0 0 0 [5,5,3,2,4,0,1]))) (DG 6 1))) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1580 1 2 0 0 [0,2,3,1,5,4])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (DR 0) (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DG 6 0) (DN (SW 1594 1 2 0 0 [0,0,2,3,1,5,4]))) (DG 7 1))) (DL 1))) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (SB (SW 6890 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (SB (SW 6890 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6) (DF 6)) (SB (SW 1474 0 2 0 0 [2,0,1,3,4,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1585 0 2 0 0 [2,0,1,3,4,5])))
]
private theorem sl234_ok : checkNarSlice certNarTbl 19163 sl234 = true := rfl

private def sl235 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16881 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 9607 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 9567 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1777 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1744 1 0 0 0 [7,7,4,3,6,0,1]))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 8) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1777 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DR 2) (DN (SW 1744 1 2 0 0 [0,0,3,4,1,7,6]))) (DL 2))) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1474 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl235_ok : checkNarSlice certNarTbl 19164 sl235 = true := rfl

private def sl236 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DG 2 1) (DN (SW 16974 0 1 2 3 [0,1,2,3,4,5,6,7,8]))) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 1777 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (DN (SW 1744 1 2 0 0 [7,7,4,3,8,5,6]))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2) (DF 2)) (SB (SW 1777 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DG 2 1) (DN (SW 1744 1 3 0 0 [5,5,3,4,6,7,8]))) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 6) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 3870 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (SB (SW 3870 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1474 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl236_ok : checkNarSlice certNarTbl 19165 sl236 = true := rfl

private def sl237 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 16882 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0))) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (SB (SW 1777 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1744 1 0 0 0 [7,7,4,3,6,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 1) (DF 1) (DF 1) (DF 1)) (SB (SW 1777 1 2 0 0 [0,0,3,4,1,7,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (DR 1) (BS 3 (BP 3 (DN (SW 1744 1 2 0 0 [0,0,3,4,1,7,6])) (DR 2)) (DL 2))) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 9607 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1474 0 2 0 0 [3,0,1,4,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl237_ok : checkNarSlice certNarTbl 19166 sl237 = true := rfl

private def sl238 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 16912 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3035 0 1 2 0 [7,0,1,8,4,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3035 0 3 1 0 [5,2,0,6,8,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3035 0 2 3 0 [3,1,2,4,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 449 1 2 0 0 [0,4,1])) (DF 0) (DF 0) (SB (SW 4938 1 2 3 0 [0,3,4,1,5,6,2,8])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17029 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 7109 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl238_ok : checkNarSlice certNarTbl 19167 sl238 = true := rfl

private def sl239 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17033 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4086 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 2 3 0 0 [3,5,6,4,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 17094 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 5117 1 2 3 0 [0,3,4,1,5,6,7,8])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1782 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,6,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17036 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 7169 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (SB (SW 7169 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1783 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1565 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl239_ok : checkNarSlice certNarTbl 19169 sl239 = true := rfl

private def sl240 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17043 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6229 0 1 2 0 [2,0,1,3,5,4,6,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1575 0 1 0 0 [6,1,0,7,3,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 6))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1575 0 2 0 0 [3,0,1,4,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 926 1 2 0 0 [0,3,4,1,7])) (DF 0) (DF 0) (SB (SW 1902 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl240_ok : checkNarSlice certNarTbl 19172 sl240 = true := rfl

private def st_19173 : NState := [(NF [0,1,0] [[1],[2]] [] [] 7 7),(NF [0,2,0] [[1],[2]] [] [] 7 7),(NF [0,3,0] [[1],[2]] [] [] 7 7),(NF [1,0,1] [[2],[1]] [] [] 7 7),(NF [1,2,1] [[2],[2]] [] [] 7 7),(NF [1,3,1] [[2],[2]] [] [] 7 7),(NF [2,0,2] [[2],[1]] [] [] 7 7),(NF [2,3,2] [[2],[2]] [] [] 7 7),(NF [3,0,3] [[2],[1]] [] [] 7 7)]
private def t51 : NarTree := (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17044 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3037 0 1 2 0 [8,0,1,5,4,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 8)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3036 0 3 1 0 [6,2,0,7,5,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 6))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7796 0 2 3 0 [3,0,1,2,4,6,7,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0))
private theorem t51_ok : checkNarTree certNarTbl st_19173 1 t51 = true := rfl
private def t50 : NarTree := FR 0 t51 (SB (SW 688 1 2 0 0 [0,3,4,6])) (DF 0) (DF 0) (TR (FR 1 (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4253 2 3 1 0 [1,6,7,2,0,4,5])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1003 1 2 0 0 [0,4,3,1,6])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 247 1 3 0 0 [0,3,5])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 5) (DF 1) (DF 1) (DF 1))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 163 2 0 0 0 [0,2,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0) (DF 0)
private theorem t50_ok : checkNarTree certNarTbl st_19173 0 t50 = true := checkNarTree_freeze_fast_of rfl t51_ok rfl
private theorem st_19173_ok : ∃ st tr, certNarTbl.get 19173 = some st ∧ checkNarRoot certNarTbl st tr = true :=
  nar_state_of_get_root (st := st_19173) (tr := t50) rfl (checkNarRoot_of rfl t50_ok)

private def sl241 : List NarTree := [
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17045 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4589 0 1 2 0 [2,0,1,3,5,4,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4271 1 0 3 0 [6,4,3,5,0,1,7])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (SB (SW 4960 1 2 3 0 [0,3,4,5,1,6,7,8])) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,6])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 91 1 0 0 0 [0,7,4])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,5,3])) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 6) (DF 1) (DF 1) (DF 1))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 0 2 0 0 [3,3,1,4,6])) (DF 0) (DF 0) (DF 0))
]
private theorem sl241_ok : checkNarSlice certNarTbl 19174 sl241 = true := rfl

private def sl242 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17046 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3035 0 1 2 0 [7,0,1,8,4,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (DL 7)))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3035 0 3 1 0 [5,2,0,6,8,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (DL 5))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3035 0 2 3 0 [3,1,2,4,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (DL 3))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 688 1 2 0 0 [0,3,4,5])) (DF 0) (DF 0) (SB (SW 4938 1 2 3 0 [0,3,4,1,5,6,2,8])) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl242_ok : checkNarSlice certNarTbl 19175 sl242 = true := rfl

private def sl243 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17047 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (DG 2 0))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1585 1 3 0 0 [5,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1585 2 3 0 0 [3,5,6,4,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (DG 0 0)))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 6943 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (SB (SW 6943 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17055 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 7109 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl243_ok : checkNarSlice certNarTbl 19176 sl243 = true := rfl

private def sl244 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17056 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 3277 3 2 1 0 [2,6,8,0,5,3])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,0,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 3 0 0 [0,2,6,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17057 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1483 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1783 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl244_ok : checkNarSlice certNarTbl 19178 sl244 = true := rfl

private def sl245 : List NarTree := [
  (FR 0 (FR 3 (FR 1 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17062 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1575 0 1 0 0 [4,1,0,5,2,3])) (DG 6 0)) (DG 6 1)) (DG 0 1)) (DG 0 0))) (DL 4)))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1575 0 2 0 0 [2,0,1,3,4,5])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (DL 2))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 6494 1 0 2 0 [7,2,3,6,0,1,8,5,4])) (DF 6) (DF 6) (DF 6)) (SB (SW 926 1 2 0 0 [0,2,3,1,5])) (DF 0) (DF 0) (SB (SW 1902 1 2 0 0 [0,0,2,3,1,1,5,4])) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 0 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17064 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 0 1 0 0 [7,7,0,8,4])) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 5702 1 0 3 0 [5,3,2,4,0,1,6,7])) (DF 1) (DF 1) (DF 1)) (SB (SW 688 1 3 0 0 [0,2,4,7])) (DF 0) (DF 0) (SB (SW 6891 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 0 2 0 0 [2,2,1,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl245_ok : checkNarSlice certNarTbl 19180 sl245 = true := rfl

private def sl246 : List NarTree := [
  (FR 1 (FR 3 (FR 0 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17065 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 4 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5617 1 0 3 0 [5,3,2,4,0,1,6,8])) (DG 4 1)) (DG 4 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (DG 1 0))))) (DF 1) (DF 1) (DF 1)) (SB (SW 688 1 3 0 0 [0,2,4,6])) (DF 0) (DF 0) (TR (FR 2 (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 4 1)) (DG 4 0)) (DR 1)) (DL 1)) (DR 0)) (DL 0))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 91 1 0 0 0 [0,4,2])) (DG 3 1)) (DG 3 0)) (DR 0)) (DL 0)))) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 4) (DF 4) (DF 4) (DF 4) (SB (SW 1002 0 1 0 0 [6,6,0,7,4])) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1002 0 2 0 0 [2,2,1,3,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl246_ok : checkNarSlice certNarTbl 19182 sl246 = true := rfl

private def sl247 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17090 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 17100 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 740 2 3 0 0 [1,2,8,6])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 792 0 3 0 0 [1,2,6,8])) (DF 1)) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,0,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 3 0 0 [0,2,6,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17100 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 6233 0 1 3 0 [1,0,2,3,4,5,6,7])) (DG 2 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0)))))) (DF 1)) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,0,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 3 0 0 [0,2,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl247_ok : checkNarSlice certNarTbl 19183 sl247 = true := rfl

private def sl248 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17092 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4086 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 2 3 0 0 [3,5,6,4,7])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 17093 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1002 0 1 0 0 [6,6,0,7,5])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 3 0 0 [0,2,6,7])) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DN (SW 17094 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4087 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1782 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 2 3 0 0 [3,6,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl248_ok : checkNarSlice certNarTbl 19185 sl248 = true := rfl

private def sl249 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17097 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,6,8,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 792 0 2 0 0 [2,1,6,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1002 0 1 0 0 [6,6,0,7,4])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 2 0 0 [0,1,6,7])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17098 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 5) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,5,7,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 792 0 2 0 0 [2,1,5,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 2 0 0 [0,1,5,6])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 1002 0 1 0 0 [5,5,0,6,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl249_ok : checkNarSlice certNarTbl 19188 sl249 = true := rfl

private def sl250 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17099 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 4047 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (SB (SW 4047 1 2 3 0 [0,3,4,5,6,7,8])) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1783 1 2 0 0 [7,7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1783 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1565 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17105 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 1337 1 2 0 0 [0,0,2,3,1,5])) (DG 6 0)) (DG 7 1)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 5239 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1002 0 1 0 0 [4,4,0,5,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 2 0 0 [0,1,4,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl250_ok : checkNarSlice certNarTbl 19190 sl250 = true := rfl

private def sl251 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17106 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DN (SW 1337 1 2 0 0 [0,0,2,3,1,5])) (DG 6 0))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 5239 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1002 0 1 0 0 [4,4,0,5,3])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 792 0 2 0 0 [0,1,4,5])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 3 (FR 1 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17137 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (DG 0 1) (DG 0 1)) (DG 0 0))))) (SB (SW 688 1 2 0 0 [0,1,2,4])) (DF 0) (DF 0) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9088 1 2 3 0 [0,1,2,3,5,4,6,8,7])) (DG 3 1)) (DG 3 0)) (DG 2 1)) (DG 2 0)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 0 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3053 0 2 3 0 [1,2,4,5,6,3])) (DR 3)) (DL 3)) (DR 2)) (DL 2))) (DL 1))) (DF 1) (DF 0) (DF 0) (TR (D (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1077 2 3 0 0 [0,3,2,4,1])) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0))) (DF 0) (DF 0) (DF 0)) (DF 3) (DF 3) (DF 3) (DF 3) (SB (SW 1002 0 1 0 0 [7,7,0,8,3])) (DF 3) (DF 3) (DF 3)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 1002 0 1 0 0 [4,4,0,5,2])) (DF 2) (DF 2) (DF 2))
]
private theorem sl251_ok : checkNarSlice certNarTbl 19192 sl251 = true := rfl

private def sl252 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17542 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17240 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1585 1 3 0 0 [5,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1585 1 3 0 0 [5,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1585 2 3 0 0 [3,5,6,4,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1585 2 3 0 0 [3,5,6,4,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 6943 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl252_ok : checkNarSlice certNarTbl 19194 sl252 = true := rfl

private def sl253 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17547 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17236 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,7,8])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17552 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17250 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DN (SW 17255 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,7,8])) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl253_ok : checkNarSlice certNarTbl 19195 sl253 = true := rfl

private def sl254 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17549 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17252 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17550 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17253 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 3277 3 2 1 0 [2,6,8,0,5,3])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2580 0 1 3 0 [1,0,2,4,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1782 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl254_ok : checkNarSlice certNarTbl 19197 sl254 = true := rfl

private def sl255 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17551 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17254 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1483 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2580 0 1 3 0 [1,0,2,3,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2580 0 2 3 0 [0,1,2,5,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17554 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17292 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 6 0)) (DG 7 1)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 3993 1 2 0 0 [7,3,2,5,4,0,1])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl255_ok : checkNarSlice certNarTbl 19199 sl255 = true := rfl

private def sl256 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17555 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17293 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 6 0))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 3993 1 2 0 0 [7,3,2,5,4,0,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17562 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17358 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (BS 3 (DG 2 0) (BP 3 (DN (SW 17379 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 740 2 3 0 0 [1,2,8,6])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2580 0 1 3 0 [1,0,2,4,8])) (DF 1)) (DF 2) (SB (SW 1782 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl256_ok : checkNarSlice certNarTbl 19201 sl256 = true := rfl

private def sl257 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17561 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17378 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (SB (SW 7169 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 2580 0 1 2 0 [2,0,1,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2580 0 1 3 0 [1,0,2,3,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1565 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12458 0 1 2 3 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17376 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,6,8,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 2580 0 1 2 0 [2,0,1,5,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [3,1,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl257_ok : checkNarSlice certNarTbl 19203 sl257 = true := rfl

private def sl258 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17563 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17382 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 1337 1 2 0 0 [0,0,2,3,1,5])) (DG 6 0)) (DG 7 1)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 4087 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17564 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17383 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DN (SW 1337 1 2 0 0 [0,0,2,3,1,5])) (DG 6 0))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 4087 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl258_ok : checkNarSlice certNarTbl 19205 sl258 = true := rfl

private def sl259 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17598 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17254 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (SB (SW 7164 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 1483 1 2 0 0 [7,4,3,8,5,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2579 0 1 3 0 [1,0,2,3,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 2579 0 2 3 0 [0,1,2,5,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl259_ok : checkNarSlice certNarTbl 19207 sl259 = true := rfl

private def sl260 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17599 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17240 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 1585 1 2 0 0 [7,4,3,8,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1585 1 3 0 0 [5,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1585 1 3 0 0 [5,3,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1585 2 3 0 0 [3,5,6,4,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1585 2 3 0 0 [3,5,6,4,8,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 4) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 6943 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl260_ok : checkNarSlice certNarTbl 19208 sl260 = true := rfl

private def sl261 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17724 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17236 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2)) (DL 2)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,7,8])) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17219 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DR 0) (DG 2 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 786 0 1 0 0 [2,0,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl261_ok : checkNarSlice certNarTbl 19209 sl261 = true := rfl

private def sl262 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17251 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17725 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17252 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 1074 1 2 0 0 [0,3,4,1,7])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 6261 0 1 2 0 [2,0,1,3,5,4,7,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl262_ok : checkNarSlice certNarTbl 19211 sl262 = true := rfl

private def sl263 : List NarTree := [
  (FR 1 (FR 3 (FR 2 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17726 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17253 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 4251 1 2 3 0 [0,3,4,5,1,7,8])) (DR 2))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 2580 0 1 3 0 [1,0,2,4,8])) (DF 1) (DF 1) (DF 1)) (DF 2) (SB (SW 1782 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,7])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17727 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17220 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 6 0))) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 7426 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 0))
]
private theorem sl263_ok : checkNarSlice certNarTbl 19213 sl263 = true := rfl

private def sl264 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17728 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17292 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1074 1 2 0 0 [0,2,3,1,5])) (DG 6 0)) (DG 7 1)) (DR 1)) (DL 1)) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 7426 1 2 0 0 [7,3,2,8,5,4,6,0,1])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [3,3,5,4,2,1,0])) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17379 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DR 0) (DG 1 0)) (BP 0 (DR 0) (BS 1 (BP 1 (BS 3 (DG 2 0) (BP 3 (DN (SW 1983 0 1 3 0 [1,0,7])) (DG 2 1))) (DG 0 1)) (DG 0 0)))))) (DF 1)) (DF 2) (SB (SW 1782 1 0 0 0 [7,7,5,3,6,0,2])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 3 0 0 [3,2,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl264_ok : checkNarSlice certNarTbl 19215 sl264 = true := rfl

private def sl265 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17227 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 2 0 0 [3,0,1,4,7])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17361 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 2 0 0 [3,0,1,4,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17362 0 1 2 3 [0,1,2,3,4,5,6,7,8])))))) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 2 3 0 0 [3,5,6,4,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl265_ok : checkNarSlice certNarTbl 19217 sl265 = true := rfl

private def sl266 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (DG 1 1) (BS 3 (BP 3 (DN (SW 17372 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)))) (DG 0 1)) (DG 0 0))))) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 3951 1 0 2 0 [7,2,3,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1127 0 2 0 0 [2,0,1,3,5])) (DF 0) (DF 0) (DF 0)) (DF 1) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17729 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17378 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (SB (SW 7169 1 2 3 0 [0,3,4,1,5,6,2,7,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 2579 0 1 2 0 [2,0,1,4,6])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 2579 0 1 3 0 [1,0,2,3,8])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1565 2 3 0 0 [3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl266_ok : checkNarSlice certNarTbl 19220 sl266 = true := rfl

private def sl267 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 12480 0 1 2 3 [0,1,2,3,4,5,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17376 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,6,8,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 2580 0 1 2 0 [2,0,1,5,8])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [3,1,7])) (DF 0) (DF 0) (DF 0)),
  (FR 2 (FR 1 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 11963 0 1 2 3 [0,1,2,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17377 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (DL 2) (BP 3 (DN (SW 773 2 3 0 0 [1,5,7,2])) (DR 2))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (SB (SW 356 0 2 0 0 [8,1,7])) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1129 2 0 0 0 [3,6,5,1,0])) (DF 0) (DF 0) (DF 0)) (DF 1) (SB (SW 8142 1 3 0 0 [6,3,4,7,8,5,0,2,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1))
]
private theorem sl267_ok : checkNarSlice certNarTbl 19222 sl267 = true := rfl

private def sl268 : List NarTree := [
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17730 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (BP 3 (DN (SW 17382 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0)) (DG 6 1)) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DN (SW 5591 1 2 3 0 [0,2,3,5,4,7,8,6])) (DG 6 0)) (DG 7 1)) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (DF 6) (DF 6) (DF 6) (SB (SW 5241 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17731 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0))) (BP 0 (DR 0) (BS 1 (BP 1 (BS 2 (DG 1 0) (BP 2 (BS 3 (DG 6 1) (BP 3 (DN (SW 17383 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 6 0))) (DG 1 1))) (DG 0 1)) (DG 0 0))))) (TR (D (BS 1 (BP 1 (BS 2 (DL 1) (BP 2 (BS 3 (BP 3 (DG 6 0) (DG 6 0)) (BP 3 (DN (SW 3119 1 2 3 0 [0,2,3,1,5,7])) (DG 6 0))) (DR 1))) (DR 0)) (DL 0)))) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 6) (SB (SW 5241 1 0 2 0 [7,2,3,6,0,1,5,4])) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6) (DF 6)) (DF 1) (SB (SW 1782 1 0 0 0 [5,5,3,2,4,0,1])) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 356 0 2 0 0 [2,1,5])) (DF 0) (DF 0) (DF 0))
]
private theorem sl268_ok : checkNarSlice certNarTbl 19224 sl268 = true := rfl

private def sl269 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17734 0 1 3 2 [0,2,1,3,5,4,8,6,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17235 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4331 2 0 1 0 [8,6,7,2,0,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5670 2 0 1 0 [8,6,7,1,0,4,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1479 1 0 0 0 [7,4,3,6,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 769 0 1 0 0 [6,0,7,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1479 2 0 0 0 [4,7,6,3,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [3,1,4,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1902 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl269_ok : checkNarSlice certNarTbl 19226 sl269 = true := rfl

private def sl270 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17732 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17230 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6234 0 1 2 0 [2,0,1,3,5,4,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3264 0 1 2 0 [8,0,1,5,4,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 9362 0 3 1 0 [6,1,2,0,7,8,3,5,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 2482 3 0 1 0 [7,6,0,5,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4179 0 2 3 0 [3,0,4,6,7,5,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4329 3 0 2 0 [5,8,2,1,4,7,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 8125 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl270_ok : checkNarSlice certNarTbl 19227 sl270 = true := rfl

private def sl271 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17733 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17232 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5669 1 0 2 0 [8,5,3,4,0,2,1,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4584 1 0 2 0 [8,5,3,4,0,1,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5668 1 0 3 0 [6,4,3,5,0,1,2,7])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4333 3 1 0 0 [7,6,5,4,3,2,0])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 8107 2 3 0 0 [4,6,7,5,8,3,1,2,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [3,1,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 8123 1 2 3 0 [0,3,4,5,1,6,7,2,8])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl271_ok : checkNarSlice certNarTbl 19228 sl271 = true := rfl

private def sl272 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17735 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17231 0 1 3 2 [0,2,1,3,5,4,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6234 0 1 2 0 [2,0,1,3,5,4,6,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9457 0 1 2 0 [2,0,1,3,5,4,6,7,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1479 1 0 0 0 [7,4,3,6,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 769 0 1 0 0 [6,0,7,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1479 2 0 0 0 [4,7,6,3,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [3,1,4,7])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 5) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1902 1 2 0 0 [0,0,3,4,1,1,7,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl272_ok : checkNarSlice certNarTbl 19229 sl272 = true := rfl

private def sl273 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17736 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17233 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 4583 1 0 2 0 [7,3,4,2,1,8,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5216 1 0 2 0 [7,3,4,0,1,8,6,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1582 1 0 0 0 [6,4,3,5,0,1])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 769 0 1 0 0 [5,0,6,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1582 2 0 0 0 [4,6,5,3,1,0])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [3,1,4,6])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 7) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1902 1 2 0 0 [0,0,3,4,1,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl273_ok : checkNarSlice certNarTbl 19230 sl273 = true := rfl

private def sl274 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17737 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17234 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 7885 0 1 2 0 [7,2,0,1,8,3,4,5,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3263 0 1 2 0 [7,0,1,8,4,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 7885 0 3 1 0 [5,1,2,0,6,7,8,3,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 3263 0 3 1 0 [5,2,0,6,8,4])) (DG 2 1)) (DG 2 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 6) (DF 2) (DF 2) (DF 2))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 7885 0 2 3 0 [3,0,1,2,4,5,6,7,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 3263 0 2 3 0 [3,1,2,4,6,8])) (DG 2 1)) (DG 2 0)) (DG 1 1)) (DG 1 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 8) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 4) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 8127 1 2 3 0 [0,3,4,1,5,6,2,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl274_ok : checkNarSlice certNarTbl 19231 sl274 = true := rfl

private def sl275 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DN (SW 17255 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (TR (D (BS 0 (BP 0 (DG 2 0) (DG 2 0)) (BP 0 (DG 2 0) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 786 0 1 0 0 [2,0,3,5])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 0 0 0 [7,7,4,3,6,0,1])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 0 0 0 [4,4,7,6,3,1,0])) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)),
  (FR 1 (FR 2 (FR 3 (FR 0 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DG 2 1))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (DG 2 0) (BP 3 (DG 2 1) (DN (SW 17251 0 1 2 3 [0,1,2,3,4,5,6,7,8])))) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 2) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0)) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2) (DF 2)) (DF 1) (DF 1) (DF 1) (DF 1) (SB (SW 1782 1 3 0 0 [5,5,3,4,6,7,8])) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (SB (SW 1782 2 3 0 0 [3,3,5,6,4,8,7])) (DF 0) (DF 0) (DF 0))
]
private theorem sl275_ok : checkNarSlice certNarTbl 19232 sl275 = true := rfl

private def sl276 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17752 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 8 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17291 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 8 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 8) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 8) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9367 0 1 2 0 [8,0,1,2,4,3,5,6,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 8) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3264 0 1 2 0 [8,0,1,4,3,7])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1479 1 0 0 0 [6,3,2,5,0,1])) (DG 4 1)) (DG 8 1)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 769 0 1 0 0 [5,0,6,3])) (DG 4 1)) (DG 8 1)) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 8) (DF 4) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1479 2 0 0 0 [3,6,5,2,1,0])) (DR 4)) (DG 8 1)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [2,1,3,6])) (DR 4)) (DG 8 1)) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1902 1 2 0 0 [0,0,2,3,1,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl276_ok : checkNarSlice certNarTbl 19234 sl276 = true := rfl

private def sl277 : List NarTree := [
  (FR 0 (FR 1 (FR 3 (FR 2 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17753 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17289 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 6 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (TR (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 5655 1 0 3 0 [5,3,2,4,0,1,6,8])) (DG 4 1)) (DG 6 1)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4585 1 0 3 0 [5,3,2,4,0,6,8])) (DG 4 1)) (DG 6 1)) (DG 0 1)) (DG 0 0)))))) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 6) (DF 4) (DF 4) (TR (FR 2 (D (BS 0 (BP 0 (DR 6) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 5665 1 0 2 0 [7,4,2,3,6,0,1,8])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 6) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 769 0 1 0 0 [6,0,7,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 8) (DF 1) (DF 1) (DF 1))) (DF 4) (DF 4) (DF 4)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 3 (FR 2 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 4327 2 0 3 0 [3,5,2,1,0,4,6])) (DR 4)) (DG 6 1)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [2,1,3,5])) (DR 4)) (DG 6 1)) (DG 1 1)) (DG 1 0))))) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1)) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4))) (DF 0) (DF 0) (DF 0)) (SB (SW 8124 1 2 3 0 [0,2,3,4,1,5,7,8,6])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl277_ok : checkNarSlice certNarTbl 19235 sl277 = true := rfl

private def sl278 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17756 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17288 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 7) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 9345 2 0 1 0 [8,5,6,7,1,0,3,2,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 3263 0 2 1 0 [7,1,0,8,6,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 1582 1 0 0 0 [6,3,2,5,0,1])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 769 0 1 0 0 [5,0,6,3])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 7) (DF 4) (DF 4) (DF 8) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 1582 2 0 0 0 [3,6,5,2,1,0])) (DR 4)) (DG 7 1)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [2,1,3,6])) (DR 4)) (DG 7 1)) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 1902 1 2 0 0 [0,0,2,3,1,1,6,5])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl278_ok : checkNarSlice certNarTbl 19236 sl278 = true := rfl

private def sl279 : List NarTree := [
  (FR 0 (FR 1 (FR 2 (FR 3 (D (BS 0 (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17757 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (BS 1 (DG 0 0) (DG 0 0)) (BS 1 (BP 1 (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 17290 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (DG 4 1)) (DG 7 1)) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 7) (DF 4) (DF 4) (TR (D (BS 0 (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 6218 0 1 2 0 [7,0,1,8,2,4,3,6])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0))) (BP 0 (DR 7) (BS 1 (BP 1 (BS 2 (BP 2 (DN (SW 769 0 1 0 0 [7,0,8,4])) (DG 1 1)) (DG 1 0)) (DG 0 1)) (DG 0 0)))))) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (TR (FR 3 (D (BS 0 (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4583 3 0 1 0 [6,7,8,1,0,5,2])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0))) (BP 0 (DG 1 0) (BS 1 (BP 1 (BS 3 (BP 3 (DN (SW 4577 3 0 1 0 [6,7,0,5,4,2,3])) (DG 4 1)) (DG 7 1)) (DG 0 1)) (DG 0 0))))) (DF 4) (DF 7) (DF 4) (DF 4) (DF 6) (DF 4) (DF 4) (DF 4))) (DF 1) (DF 1) (DF 1)) (DF 0) (DF 0) (DF 0) (DF 0) (TR (FR 2 (FR 3 (D (BS 0 (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 9341 2 3 0 0 [3,5,6,4,8,7,2,1,0])) (DR 4)) (DG 7 1)) (DG 1 1)) (DG 1 0))) (BP 0 (DG 0 0) (BS 2 (BP 2 (BS 3 (BP 3 (DN (SW 769 0 2 0 0 [2,1,3,5])) (DR 4)) (DG 7 1)) (DG 1 1)) (DG 1 0))))) (DF 4) (DF 7) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4) (DF 4)) (DF 1) (DF 1) (DF 1) (DF 1) (DF 3) (DF 1) (DF 1) (DF 1))) (DF 0) (DF 0) (DF 0)) (SB (SW 8126 1 2 3 0 [0,2,3,4,1,5,6,8,7])) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0) (DF 0))
]
private theorem sl279_ok : checkNarSlice certNarTbl 19237 sl279 = true := rfl

theorem nar_part43_ok : ∀ i, 18742 ≤ i → i < 19238 → ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hlo hhi
  by_cases h0 : i < 18943
  · 
    by_cases h1 : i < 18835
    · 
      by_cases h2 : i < 18783
      · 
        by_cases h3 : i < 18763
        · 
          by_cases h4 : i < 18751
          · 
            by_cases h5 : i < 18746
            · 
              by_cases h6 : i < 18744
              · 
                by_cases h7 : i < 18743
                · exact (by omega : 18742 = i) ▸ st_18742_ok
                · exact (by omega : 18743 = i) ▸ st_18743_ok
              · 
                by_cases h8 : i < 18745
                · exact nar_step_of_checkSlice sl0_ok i (by omega) (by change i < 18745; omega)
                · exact nar_step_of_checkSlice sl1_ok i (by omega) (by change i < 18746; omega)
            · 
              by_cases h9 : i < 18748
              · 
                by_cases h10 : i < 18747
                · exact nar_step_of_checkSlice sl2_ok i (by omega) (by change i < 18747; omega)
                · exact (by omega : 18747 = i) ▸ st_18747_ok
              · 
                by_cases h11 : i < 18749
                · exact (by omega : 18748 = i) ▸ st_18748_ok
                · 
                  by_cases h12 : i < 18750
                  · exact (by omega : 18749 = i) ▸ st_18749_ok
                  · exact (by omega : 18750 = i) ▸ st_18750_ok
          · 
            by_cases h13 : i < 18755
            · 
              by_cases h14 : i < 18753
              · 
                by_cases h15 : i < 18752
                · exact nar_step_of_checkSlice sl3_ok i (by omega) (by change i < 18752; omega)
                · exact nar_step_of_checkSlice sl4_ok i (by omega) (by change i < 18753; omega)
              · 
                by_cases h16 : i < 18754
                · exact nar_step_of_checkSlice sl5_ok i (by omega) (by change i < 18754; omega)
                · exact nar_step_of_checkSlice sl6_ok i (by omega) (by change i < 18755; omega)
            · 
              by_cases h17 : i < 18757
              · 
                by_cases h18 : i < 18756
                · exact nar_step_of_checkSlice sl7_ok i (by omega) (by change i < 18756; omega)
                · exact (by omega : 18756 = i) ▸ st_18756_ok
              · 
                by_cases h19 : i < 18758
                · exact (by omega : 18757 = i) ▸ st_18757_ok
                · 
                  by_cases h20 : i < 18761
                  · exact nar_step_of_checkSlice sl8_ok i (by omega) (by change i < 18761; omega)
                  · exact nar_step_of_checkSlice sl9_ok i (by omega) (by change i < 18763; omega)
        · 
          by_cases h21 : i < 18773
          · 
            by_cases h22 : i < 18768
            · 
              by_cases h23 : i < 18766
              · 
                by_cases h24 : i < 18765
                · exact nar_step_of_checkSlice sl10_ok i (by omega) (by change i < 18765; omega)
                · exact nar_step_of_checkSlice sl11_ok i (by omega) (by change i < 18766; omega)
              · 
                by_cases h25 : i < 18767
                · exact nar_step_of_checkSlice sl12_ok i (by omega) (by change i < 18767; omega)
                · exact nar_step_of_checkSlice sl13_ok i (by omega) (by change i < 18768; omega)
            · 
              by_cases h26 : i < 18770
              · 
                by_cases h27 : i < 18769
                · exact nar_step_of_checkSlice sl14_ok i (by omega) (by change i < 18769; omega)
                · exact nar_step_of_checkSlice sl15_ok i (by omega) (by change i < 18770; omega)
              · 
                by_cases h28 : i < 18771
                · exact nar_step_of_checkSlice sl16_ok i (by omega) (by change i < 18771; omega)
                · 
                  by_cases h29 : i < 18772
                  · exact nar_step_of_checkSlice sl17_ok i (by omega) (by change i < 18772; omega)
                  · exact nar_step_of_checkSlice sl18_ok i (by omega) (by change i < 18773; omega)
          · 
            by_cases h30 : i < 18778
            · 
              by_cases h31 : i < 18775
              · 
                by_cases h32 : i < 18774
                · exact nar_step_of_checkSlice sl19_ok i (by omega) (by change i < 18774; omega)
                · exact nar_step_of_checkSlice sl20_ok i (by omega) (by change i < 18775; omega)
              · 
                by_cases h33 : i < 18776
                · exact nar_step_of_checkSlice sl21_ok i (by omega) (by change i < 18776; omega)
                · 
                  by_cases h34 : i < 18777
                  · exact nar_step_of_checkSlice sl22_ok i (by omega) (by change i < 18777; omega)
                  · exact nar_step_of_checkSlice sl23_ok i (by omega) (by change i < 18778; omega)
            · 
              by_cases h35 : i < 18780
              · 
                by_cases h36 : i < 18779
                · exact nar_step_of_checkSlice sl24_ok i (by omega) (by change i < 18779; omega)
                · exact nar_step_of_checkSlice sl25_ok i (by omega) (by change i < 18780; omega)
              · 
                by_cases h37 : i < 18781
                · exact nar_step_of_checkSlice sl26_ok i (by omega) (by change i < 18781; omega)
                · 
                  by_cases h38 : i < 18782
                  · exact nar_step_of_checkSlice sl27_ok i (by omega) (by change i < 18782; omega)
                  · exact nar_step_of_checkSlice sl28_ok i (by omega) (by change i < 18783; omega)
      · 
        by_cases h39 : i < 18810
        · 
          by_cases h40 : i < 18795
          · 
            by_cases h41 : i < 18790
            · 
              by_cases h42 : i < 18787
              · 
                by_cases h43 : i < 18784
                · exact nar_step_of_checkSlice sl29_ok i (by omega) (by change i < 18784; omega)
                · exact nar_step_of_checkSlice sl30_ok i (by omega) (by change i < 18787; omega)
              · 
                by_cases h44 : i < 18789
                · exact nar_step_of_checkSlice sl31_ok i (by omega) (by change i < 18789; omega)
                · exact nar_step_of_checkSlice sl32_ok i (by omega) (by change i < 18790; omega)
            · 
              by_cases h45 : i < 18792
              · 
                by_cases h46 : i < 18791
                · exact nar_step_of_checkSlice sl33_ok i (by omega) (by change i < 18791; omega)
                · exact nar_step_of_checkSlice sl34_ok i (by omega) (by change i < 18792; omega)
              · 
                by_cases h47 : i < 18793
                · exact nar_step_of_checkSlice sl35_ok i (by omega) (by change i < 18793; omega)
                · 
                  by_cases h48 : i < 18794
                  · exact nar_step_of_checkSlice sl36_ok i (by omega) (by change i < 18794; omega)
                  · exact nar_step_of_checkSlice sl37_ok i (by omega) (by change i < 18795; omega)
          · 
            by_cases h49 : i < 18802
            · 
              by_cases h50 : i < 18797
              · 
                by_cases h51 : i < 18796
                · exact nar_step_of_checkSlice sl38_ok i (by omega) (by change i < 18796; omega)
                · exact nar_step_of_checkSlice sl39_ok i (by omega) (by change i < 18797; omega)
              · 
                by_cases h52 : i < 18798
                · exact nar_step_of_checkSlice sl40_ok i (by omega) (by change i < 18798; omega)
                · 
                  by_cases h53 : i < 18800
                  · exact nar_step_of_checkSlice sl41_ok i (by omega) (by change i < 18800; omega)
                  · exact nar_step_of_checkSlice sl42_ok i (by omega) (by change i < 18802; omega)
            · 
              by_cases h54 : i < 18806
              · 
                by_cases h55 : i < 18804
                · exact nar_step_of_checkSlice sl43_ok i (by omega) (by change i < 18804; omega)
                · exact nar_step_of_checkSlice sl44_ok i (by omega) (by change i < 18806; omega)
              · 
                by_cases h56 : i < 18808
                · exact nar_step_of_checkSlice sl45_ok i (by omega) (by change i < 18808; omega)
                · 
                  by_cases h57 : i < 18809
                  · exact nar_step_of_checkSlice sl46_ok i (by omega) (by change i < 18809; omega)
                  · exact nar_step_of_checkSlice sl47_ok i (by omega) (by change i < 18810; omega)
        · 
          by_cases h58 : i < 18821
          · 
            by_cases h59 : i < 18816
            · 
              by_cases h60 : i < 18814
              · 
                by_cases h61 : i < 18812
                · exact nar_step_of_checkSlice sl48_ok i (by omega) (by change i < 18812; omega)
                · exact nar_step_of_checkSlice sl49_ok i (by omega) (by change i < 18814; omega)
              · 
                by_cases h62 : i < 18815
                · exact nar_step_of_checkSlice sl50_ok i (by omega) (by change i < 18815; omega)
                · exact nar_step_of_checkSlice sl51_ok i (by omega) (by change i < 18816; omega)
            · 
              by_cases h63 : i < 18818
              · 
                by_cases h64 : i < 18817
                · exact nar_step_of_checkSlice sl52_ok i (by omega) (by change i < 18817; omega)
                · exact nar_step_of_checkSlice sl53_ok i (by omega) (by change i < 18818; omega)
              · 
                by_cases h65 : i < 18819
                · exact nar_step_of_checkSlice sl54_ok i (by omega) (by change i < 18819; omega)
                · 
                  by_cases h66 : i < 18820
                  · exact nar_step_of_checkSlice sl55_ok i (by omega) (by change i < 18820; omega)
                  · exact nar_step_of_checkSlice sl56_ok i (by omega) (by change i < 18821; omega)
          · 
            by_cases h67 : i < 18828
            · 
              by_cases h68 : i < 18824
              · 
                by_cases h69 : i < 18822
                · exact nar_step_of_checkSlice sl57_ok i (by omega) (by change i < 18822; omega)
                · exact nar_step_of_checkSlice sl58_ok i (by omega) (by change i < 18824; omega)
              · 
                by_cases h70 : i < 18826
                · exact nar_step_of_checkSlice sl59_ok i (by omega) (by change i < 18826; omega)
                · 
                  by_cases h71 : i < 18827
                  · exact nar_step_of_checkSlice sl60_ok i (by omega) (by change i < 18827; omega)
                  · exact nar_step_of_checkSlice sl61_ok i (by omega) (by change i < 18828; omega)
            · 
              by_cases h72 : i < 18830
              · 
                by_cases h73 : i < 18829
                · exact nar_step_of_checkSlice sl62_ok i (by omega) (by change i < 18829; omega)
                · exact nar_step_of_checkSlice sl63_ok i (by omega) (by change i < 18830; omega)
              · 
                by_cases h74 : i < 18832
                · exact nar_step_of_checkSlice sl64_ok i (by omega) (by change i < 18832; omega)
                · 
                  by_cases h75 : i < 18833
                  · exact nar_step_of_checkSlice sl65_ok i (by omega) (by change i < 18833; omega)
                  · exact nar_step_of_checkSlice sl66_ok i (by omega) (by change i < 18835; omega)
    · 
      by_cases h76 : i < 18879
      · 
        by_cases h77 : i < 18856
        · 
          by_cases h78 : i < 18845
          · 
            by_cases h79 : i < 18839
            · 
              by_cases h80 : i < 18837
              · 
                by_cases h81 : i < 18836
                · exact nar_step_of_checkSlice sl67_ok i (by omega) (by change i < 18836; omega)
                · exact nar_step_of_checkSlice sl68_ok i (by omega) (by change i < 18837; omega)
              · 
                by_cases h82 : i < 18838
                · exact nar_step_of_checkSlice sl69_ok i (by omega) (by change i < 18838; omega)
                · exact nar_step_of_checkSlice sl70_ok i (by omega) (by change i < 18839; omega)
            · 
              by_cases h83 : i < 18842
              · 
                by_cases h84 : i < 18840
                · exact nar_step_of_checkSlice sl71_ok i (by omega) (by change i < 18840; omega)
                · exact nar_step_of_checkSlice sl72_ok i (by omega) (by change i < 18842; omega)
              · 
                by_cases h85 : i < 18843
                · exact nar_step_of_checkSlice sl73_ok i (by omega) (by change i < 18843; omega)
                · 
                  by_cases h86 : i < 18844
                  · exact nar_step_of_checkSlice sl74_ok i (by omega) (by change i < 18844; omega)
                  · exact nar_step_of_checkSlice sl75_ok i (by omega) (by change i < 18845; omega)
          · 
            by_cases h87 : i < 18851
            · 
              by_cases h88 : i < 18847
              · 
                by_cases h89 : i < 18846
                · exact nar_step_of_checkSlice sl76_ok i (by omega) (by change i < 18846; omega)
                · exact nar_step_of_checkSlice sl77_ok i (by omega) (by change i < 18847; omega)
              · 
                by_cases h90 : i < 18849
                · exact nar_step_of_checkSlice sl78_ok i (by omega) (by change i < 18849; omega)
                · exact nar_step_of_checkSlice sl79_ok i (by omega) (by change i < 18851; omega)
            · 
              by_cases h91 : i < 18853
              · 
                by_cases h92 : i < 18852
                · exact nar_step_of_checkSlice sl80_ok i (by omega) (by change i < 18852; omega)
                · exact nar_step_of_checkSlice sl81_ok i (by omega) (by change i < 18853; omega)
              · 
                by_cases h93 : i < 18854
                · exact nar_step_of_checkSlice sl82_ok i (by omega) (by change i < 18854; omega)
                · 
                  by_cases h94 : i < 18855
                  · exact nar_step_of_checkSlice sl83_ok i (by omega) (by change i < 18855; omega)
                  · exact nar_step_of_checkSlice sl84_ok i (by omega) (by change i < 18856; omega)
        · 
          by_cases h95 : i < 18867
          · 
            by_cases h96 : i < 18861
            · 
              by_cases h97 : i < 18859
              · 
                by_cases h98 : i < 18858
                · exact nar_step_of_checkSlice sl85_ok i (by omega) (by change i < 18858; omega)
                · exact nar_step_of_checkSlice sl86_ok i (by omega) (by change i < 18859; omega)
              · 
                by_cases h99 : i < 18860
                · exact nar_step_of_checkSlice sl87_ok i (by omega) (by change i < 18860; omega)
                · exact nar_step_of_checkSlice sl88_ok i (by omega) (by change i < 18861; omega)
            · 
              by_cases h100 : i < 18864
              · 
                by_cases h101 : i < 18862
                · exact nar_step_of_checkSlice sl89_ok i (by omega) (by change i < 18862; omega)
                · exact nar_step_of_checkSlice sl90_ok i (by omega) (by change i < 18864; omega)
              · 
                by_cases h102 : i < 18865
                · exact nar_step_of_checkSlice sl91_ok i (by omega) (by change i < 18865; omega)
                · 
                  by_cases h103 : i < 18866
                  · exact nar_step_of_checkSlice sl92_ok i (by omega) (by change i < 18866; omega)
                  · exact nar_step_of_checkSlice sl93_ok i (by omega) (by change i < 18867; omega)
          · 
            by_cases h104 : i < 18874
            · 
              by_cases h105 : i < 18869
              · 
                by_cases h106 : i < 18868
                · exact nar_step_of_checkSlice sl94_ok i (by omega) (by change i < 18868; omega)
                · exact nar_step_of_checkSlice sl95_ok i (by omega) (by change i < 18869; omega)
              · 
                by_cases h107 : i < 18870
                · exact nar_step_of_checkSlice sl96_ok i (by omega) (by change i < 18870; omega)
                · 
                  by_cases h108 : i < 18872
                  · exact nar_step_of_checkSlice sl97_ok i (by omega) (by change i < 18872; omega)
                  · exact nar_step_of_checkSlice sl98_ok i (by omega) (by change i < 18874; omega)
            · 
              by_cases h109 : i < 18876
              · 
                by_cases h110 : i < 18875
                · exact (by omega : 18874 = i) ▸ st_18874_ok
                · exact (by omega : 18875 = i) ▸ st_18875_ok
              · 
                by_cases h111 : i < 18877
                · exact (by omega : 18876 = i) ▸ st_18876_ok
                · 
                  by_cases h112 : i < 18878
                  · exact (by omega : 18877 = i) ▸ st_18877_ok
                  · exact (by omega : 18878 = i) ▸ st_18878_ok
      · 
        by_cases h113 : i < 18903
        · 
          by_cases h114 : i < 18889
          · 
            by_cases h115 : i < 18883
            · 
              by_cases h116 : i < 18881
              · 
                by_cases h117 : i < 18880
                · exact nar_step_of_checkSlice sl99_ok i (by omega) (by change i < 18880; omega)
                · exact nar_step_of_checkSlice sl100_ok i (by omega) (by change i < 18881; omega)
              · 
                by_cases h118 : i < 18882
                · exact (by omega : 18881 = i) ▸ st_18881_ok
                · exact nar_step_of_checkSlice sl101_ok i (by omega) (by change i < 18883; omega)
            · 
              by_cases h119 : i < 18885
              · 
                by_cases h120 : i < 18884
                · exact nar_step_of_checkSlice sl102_ok i (by omega) (by change i < 18884; omega)
                · exact nar_step_of_checkSlice sl103_ok i (by omega) (by change i < 18885; omega)
              · 
                by_cases h121 : i < 18886
                · exact nar_step_of_checkSlice sl104_ok i (by omega) (by change i < 18886; omega)
                · 
                  by_cases h122 : i < 18887
                  · exact nar_step_of_checkSlice sl105_ok i (by omega) (by change i < 18887; omega)
                  · exact nar_step_of_checkSlice sl106_ok i (by omega) (by change i < 18889; omega)
          · 
            by_cases h123 : i < 18898
            · 
              by_cases h124 : i < 18894
              · 
                by_cases h125 : i < 18891
                · exact nar_step_of_checkSlice sl107_ok i (by omega) (by change i < 18891; omega)
                · exact nar_step_of_checkSlice sl108_ok i (by omega) (by change i < 18894; omega)
              · 
                by_cases h126 : i < 18896
                · exact nar_step_of_checkSlice sl109_ok i (by omega) (by change i < 18896; omega)
                · 
                  by_cases h127 : i < 18897
                  · exact nar_step_of_checkSlice sl110_ok i (by omega) (by change i < 18897; omega)
                  · exact (by omega : 18897 = i) ▸ st_18897_ok
            · 
              by_cases h128 : i < 18900
              · 
                by_cases h129 : i < 18899
                · exact (by omega : 18898 = i) ▸ st_18898_ok
                · exact (by omega : 18899 = i) ▸ st_18899_ok
              · 
                by_cases h130 : i < 18901
                · exact (by omega : 18900 = i) ▸ st_18900_ok
                · 
                  by_cases h131 : i < 18902
                  · exact (by omega : 18901 = i) ▸ st_18901_ok
                  · exact (by omega : 18902 = i) ▸ st_18902_ok
        · 
          by_cases h132 : i < 18920
          · 
            by_cases h133 : i < 18911
            · 
              by_cases h134 : i < 18907
              · 
                by_cases h135 : i < 18905
                · exact nar_step_of_checkSlice sl111_ok i (by omega) (by change i < 18905; omega)
                · exact nar_step_of_checkSlice sl112_ok i (by omega) (by change i < 18907; omega)
              · 
                by_cases h136 : i < 18909
                · exact nar_step_of_checkSlice sl113_ok i (by omega) (by change i < 18909; omega)
                · exact nar_step_of_checkSlice sl114_ok i (by omega) (by change i < 18911; omega)
            · 
              by_cases h137 : i < 18914
              · 
                by_cases h138 : i < 18913
                · exact nar_step_of_checkSlice sl115_ok i (by omega) (by change i < 18913; omega)
                · exact nar_step_of_checkSlice sl116_ok i (by omega) (by change i < 18914; omega)
              · 
                by_cases h139 : i < 18915
                · exact nar_step_of_checkSlice sl117_ok i (by omega) (by change i < 18915; omega)
                · 
                  by_cases h140 : i < 18917
                  · exact nar_step_of_checkSlice sl118_ok i (by omega) (by change i < 18917; omega)
                  · exact nar_step_of_checkSlice sl119_ok i (by omega) (by change i < 18920; omega)
          · 
            by_cases h141 : i < 18933
            · 
              by_cases h142 : i < 18926
              · 
                by_cases h143 : i < 18923
                · exact nar_step_of_checkSlice sl120_ok i (by omega) (by change i < 18923; omega)
                · exact nar_step_of_checkSlice sl121_ok i (by omega) (by change i < 18926; omega)
              · 
                by_cases h144 : i < 18928
                · exact nar_step_of_checkSlice sl122_ok i (by omega) (by change i < 18928; omega)
                · 
                  by_cases h145 : i < 18931
                  · exact nar_step_of_checkSlice sl123_ok i (by omega) (by change i < 18931; omega)
                  · exact nar_step_of_checkSlice sl124_ok i (by omega) (by change i < 18933; omega)
            · 
              by_cases h146 : i < 18936
              · 
                by_cases h147 : i < 18934
                · exact nar_step_of_checkSlice sl125_ok i (by omega) (by change i < 18934; omega)
                · exact nar_step_of_checkSlice sl126_ok i (by omega) (by change i < 18936; omega)
              · 
                by_cases h148 : i < 18939
                · exact nar_step_of_checkSlice sl127_ok i (by omega) (by change i < 18939; omega)
                · 
                  by_cases h149 : i < 18941
                  · exact nar_step_of_checkSlice sl128_ok i (by omega) (by change i < 18941; omega)
                  · exact nar_step_of_checkSlice sl129_ok i (by omega) (by change i < 18943; omega)
  · 
    by_cases h150 : i < 19093
    · 
      by_cases h151 : i < 19023
      · 
        by_cases h152 : i < 18985
        · 
          by_cases h153 : i < 18965
          · 
            by_cases h154 : i < 18951
            · 
              by_cases h155 : i < 18947
              · 
                by_cases h156 : i < 18945
                · exact nar_step_of_checkSlice sl130_ok i (by omega) (by change i < 18945; omega)
                · exact nar_step_of_checkSlice sl131_ok i (by omega) (by change i < 18947; omega)
              · 
                by_cases h157 : i < 18949
                · exact nar_step_of_checkSlice sl132_ok i (by omega) (by change i < 18949; omega)
                · exact nar_step_of_checkSlice sl133_ok i (by omega) (by change i < 18951; omega)
            · 
              by_cases h158 : i < 18957
              · 
                by_cases h159 : i < 18954
                · exact nar_step_of_checkSlice sl134_ok i (by omega) (by change i < 18954; omega)
                · exact nar_step_of_checkSlice sl135_ok i (by omega) (by change i < 18957; omega)
              · 
                by_cases h160 : i < 18960
                · exact nar_step_of_checkSlice sl136_ok i (by omega) (by change i < 18960; omega)
                · 
                  by_cases h161 : i < 18962
                  · exact nar_step_of_checkSlice sl137_ok i (by omega) (by change i < 18962; omega)
                  · exact nar_step_of_checkSlice sl138_ok i (by omega) (by change i < 18965; omega)
          · 
            by_cases h162 : i < 18976
            · 
              by_cases h163 : i < 18971
              · 
                by_cases h164 : i < 18968
                · exact nar_step_of_checkSlice sl139_ok i (by omega) (by change i < 18968; omega)
                · exact nar_step_of_checkSlice sl140_ok i (by omega) (by change i < 18971; omega)
              · 
                by_cases h165 : i < 18974
                · exact nar_step_of_checkSlice sl141_ok i (by omega) (by change i < 18974; omega)
                · exact nar_step_of_checkSlice sl142_ok i (by omega) (by change i < 18976; omega)
            · 
              by_cases h166 : i < 18979
              · 
                by_cases h167 : i < 18977
                · exact nar_step_of_checkSlice sl143_ok i (by omega) (by change i < 18977; omega)
                · exact nar_step_of_checkSlice sl144_ok i (by omega) (by change i < 18979; omega)
              · 
                by_cases h168 : i < 18981
                · exact nar_step_of_checkSlice sl145_ok i (by omega) (by change i < 18981; omega)
                · 
                  by_cases h169 : i < 18983
                  · exact nar_step_of_checkSlice sl146_ok i (by omega) (by change i < 18983; omega)
                  · exact nar_step_of_checkSlice sl147_ok i (by omega) (by change i < 18985; omega)
        · 
          by_cases h170 : i < 19003
          · 
            by_cases h171 : i < 18993
            · 
              by_cases h172 : i < 18989
              · 
                by_cases h173 : i < 18987
                · exact nar_step_of_checkSlice sl148_ok i (by omega) (by change i < 18987; omega)
                · exact nar_step_of_checkSlice sl149_ok i (by omega) (by change i < 18989; omega)
              · 
                by_cases h174 : i < 18991
                · exact nar_step_of_checkSlice sl150_ok i (by omega) (by change i < 18991; omega)
                · exact nar_step_of_checkSlice sl151_ok i (by omega) (by change i < 18993; omega)
            · 
              by_cases h175 : i < 18998
              · 
                by_cases h176 : i < 18995
                · exact nar_step_of_checkSlice sl152_ok i (by omega) (by change i < 18995; omega)
                · exact nar_step_of_checkSlice sl153_ok i (by omega) (by change i < 18998; omega)
              · 
                by_cases h177 : i < 19000
                · exact nar_step_of_checkSlice sl154_ok i (by omega) (by change i < 19000; omega)
                · 
                  by_cases h178 : i < 19001
                  · exact nar_step_of_checkSlice sl155_ok i (by omega) (by change i < 19001; omega)
                  · exact nar_step_of_checkSlice sl156_ok i (by omega) (by change i < 19003; omega)
          · 
            by_cases h179 : i < 19014
            · 
              by_cases h180 : i < 19007
              · 
                by_cases h181 : i < 19005
                · exact nar_step_of_checkSlice sl157_ok i (by omega) (by change i < 19005; omega)
                · exact nar_step_of_checkSlice sl158_ok i (by omega) (by change i < 19007; omega)
              · 
                by_cases h182 : i < 19009
                · exact nar_step_of_checkSlice sl159_ok i (by omega) (by change i < 19009; omega)
                · 
                  by_cases h183 : i < 19011
                  · exact nar_step_of_checkSlice sl160_ok i (by omega) (by change i < 19011; omega)
                  · exact nar_step_of_checkSlice sl161_ok i (by omega) (by change i < 19014; omega)
            · 
              by_cases h184 : i < 19019
              · 
                by_cases h185 : i < 19017
                · exact nar_step_of_checkSlice sl162_ok i (by omega) (by change i < 19017; omega)
                · exact nar_step_of_checkSlice sl163_ok i (by omega) (by change i < 19019; omega)
              · 
                by_cases h186 : i < 19021
                · exact nar_step_of_checkSlice sl164_ok i (by omega) (by change i < 19021; omega)
                · 
                  by_cases h187 : i < 19022
                  · exact nar_step_of_checkSlice sl165_ok i (by omega) (by change i < 19022; omega)
                  · exact nar_step_of_checkSlice sl166_ok i (by omega) (by change i < 19023; omega)
      · 
        by_cases h188 : i < 19046
        · 
          by_cases h189 : i < 19032
          · 
            by_cases h190 : i < 19027
            · 
              by_cases h191 : i < 19025
              · 
                by_cases h192 : i < 19024
                · exact nar_step_of_checkSlice sl167_ok i (by omega) (by change i < 19024; omega)
                · exact nar_step_of_checkSlice sl168_ok i (by omega) (by change i < 19025; omega)
              · 
                by_cases h193 : i < 19026
                · exact nar_step_of_checkSlice sl169_ok i (by omega) (by change i < 19026; omega)
                · exact nar_step_of_checkSlice sl170_ok i (by omega) (by change i < 19027; omega)
            · 
              by_cases h194 : i < 19029
              · 
                by_cases h195 : i < 19028
                · exact nar_step_of_checkSlice sl171_ok i (by omega) (by change i < 19028; omega)
                · exact nar_step_of_checkSlice sl172_ok i (by omega) (by change i < 19029; omega)
              · 
                by_cases h196 : i < 19030
                · exact nar_step_of_checkSlice sl173_ok i (by omega) (by change i < 19030; omega)
                · 
                  by_cases h197 : i < 19031
                  · exact nar_step_of_checkSlice sl174_ok i (by omega) (by change i < 19031; omega)
                  · exact nar_step_of_checkSlice sl175_ok i (by omega) (by change i < 19032; omega)
          · 
            by_cases h198 : i < 19038
            · 
              by_cases h199 : i < 19034
              · 
                by_cases h200 : i < 19033
                · exact nar_step_of_checkSlice sl176_ok i (by omega) (by change i < 19033; omega)
                · exact nar_step_of_checkSlice sl177_ok i (by omega) (by change i < 19034; omega)
              · 
                by_cases h201 : i < 19035
                · exact nar_step_of_checkSlice sl178_ok i (by omega) (by change i < 19035; omega)
                · 
                  by_cases h202 : i < 19036
                  · exact nar_step_of_checkSlice sl179_ok i (by omega) (by change i < 19036; omega)
                  · exact nar_step_of_checkSlice sl180_ok i (by omega) (by change i < 19038; omega)
            · 
              by_cases h203 : i < 19040
              · 
                by_cases h204 : i < 19039
                · exact nar_step_of_checkSlice sl181_ok i (by omega) (by change i < 19039; omega)
                · exact nar_step_of_checkSlice sl182_ok i (by omega) (by change i < 19040; omega)
              · 
                by_cases h205 : i < 19042
                · exact nar_step_of_checkSlice sl183_ok i (by omega) (by change i < 19042; omega)
                · 
                  by_cases h206 : i < 19044
                  · exact nar_step_of_checkSlice sl184_ok i (by omega) (by change i < 19044; omega)
                  · exact nar_step_of_checkSlice sl185_ok i (by omega) (by change i < 19046; omega)
        · 
          by_cases h207 : i < 19073
          · 
            by_cases h208 : i < 19058
            · 
              by_cases h209 : i < 19052
              · 
                by_cases h210 : i < 19049
                · exact nar_step_of_checkSlice sl186_ok i (by omega) (by change i < 19049; omega)
                · exact nar_step_of_checkSlice sl187_ok i (by omega) (by change i < 19052; omega)
              · 
                by_cases h211 : i < 19055
                · exact nar_step_of_checkSlice sl188_ok i (by omega) (by change i < 19055; omega)
                · exact nar_step_of_checkSlice sl189_ok i (by omega) (by change i < 19058; omega)
            · 
              by_cases h212 : i < 19064
              · 
                by_cases h213 : i < 19061
                · exact nar_step_of_checkSlice sl190_ok i (by omega) (by change i < 19061; omega)
                · exact nar_step_of_checkSlice sl191_ok i (by omega) (by change i < 19064; omega)
              · 
                by_cases h214 : i < 19067
                · exact nar_step_of_checkSlice sl192_ok i (by omega) (by change i < 19067; omega)
                · 
                  by_cases h215 : i < 19070
                  · exact nar_step_of_checkSlice sl193_ok i (by omega) (by change i < 19070; omega)
                  · exact nar_step_of_checkSlice sl194_ok i (by omega) (by change i < 19073; omega)
          · 
            by_cases h216 : i < 19081
            · 
              by_cases h217 : i < 19078
              · 
                by_cases h218 : i < 19076
                · exact nar_step_of_checkSlice sl195_ok i (by omega) (by change i < 19076; omega)
                · exact nar_step_of_checkSlice sl196_ok i (by omega) (by change i < 19078; omega)
              · 
                by_cases h219 : i < 19079
                · exact nar_step_of_checkSlice sl197_ok i (by omega) (by change i < 19079; omega)
                · 
                  by_cases h220 : i < 19080
                  · exact nar_step_of_checkSlice sl198_ok i (by omega) (by change i < 19080; omega)
                  · exact nar_step_of_checkSlice sl199_ok i (by omega) (by change i < 19081; omega)
            · 
              by_cases h221 : i < 19085
              · 
                by_cases h222 : i < 19083
                · exact nar_step_of_checkSlice sl200_ok i (by omega) (by change i < 19083; omega)
                · exact nar_step_of_checkSlice sl201_ok i (by omega) (by change i < 19085; omega)
              · 
                by_cases h223 : i < 19087
                · exact nar_step_of_checkSlice sl202_ok i (by omega) (by change i < 19087; omega)
                · 
                  by_cases h224 : i < 19090
                  · exact nar_step_of_checkSlice sl203_ok i (by omega) (by change i < 19090; omega)
                  · exact nar_step_of_checkSlice sl204_ok i (by omega) (by change i < 19093; omega)
    · 
      by_cases h225 : i < 19175
      · 
        by_cases h226 : i < 19149
        · 
          by_cases h227 : i < 19118
          · 
            by_cases h228 : i < 19105
            · 
              by_cases h229 : i < 19099
              · 
                by_cases h230 : i < 19096
                · exact nar_step_of_checkSlice sl205_ok i (by omega) (by change i < 19096; omega)
                · exact nar_step_of_checkSlice sl206_ok i (by omega) (by change i < 19099; omega)
              · 
                by_cases h231 : i < 19102
                · exact nar_step_of_checkSlice sl207_ok i (by omega) (by change i < 19102; omega)
                · exact nar_step_of_checkSlice sl208_ok i (by omega) (by change i < 19105; omega)
            · 
              by_cases h232 : i < 19109
              · 
                by_cases h233 : i < 19107
                · exact nar_step_of_checkSlice sl209_ok i (by omega) (by change i < 19107; omega)
                · exact nar_step_of_checkSlice sl210_ok i (by omega) (by change i < 19109; omega)
              · 
                by_cases h234 : i < 19112
                · exact nar_step_of_checkSlice sl211_ok i (by omega) (by change i < 19112; omega)
                · 
                  by_cases h235 : i < 19115
                  · exact nar_step_of_checkSlice sl212_ok i (by omega) (by change i < 19115; omega)
                  · exact nar_step_of_checkSlice sl213_ok i (by omega) (by change i < 19118; omega)
          · 
            by_cases h236 : i < 19134
            · 
              by_cases h237 : i < 19124
              · 
                by_cases h238 : i < 19121
                · exact nar_step_of_checkSlice sl214_ok i (by omega) (by change i < 19121; omega)
                · exact nar_step_of_checkSlice sl215_ok i (by omega) (by change i < 19124; omega)
              · 
                by_cases h239 : i < 19127
                · exact nar_step_of_checkSlice sl216_ok i (by omega) (by change i < 19127; omega)
                · 
                  by_cases h240 : i < 19130
                  · exact nar_step_of_checkSlice sl217_ok i (by omega) (by change i < 19130; omega)
                  · exact nar_step_of_checkSlice sl218_ok i (by omega) (by change i < 19134; omega)
            · 
              by_cases h241 : i < 19140
              · 
                by_cases h242 : i < 19137
                · exact nar_step_of_checkSlice sl219_ok i (by omega) (by change i < 19137; omega)
                · exact nar_step_of_checkSlice sl220_ok i (by omega) (by change i < 19140; omega)
              · 
                by_cases h243 : i < 19143
                · exact nar_step_of_checkSlice sl221_ok i (by omega) (by change i < 19143; omega)
                · 
                  by_cases h244 : i < 19146
                  · exact nar_step_of_checkSlice sl222_ok i (by omega) (by change i < 19146; omega)
                  · exact nar_step_of_checkSlice sl223_ok i (by omega) (by change i < 19149; omega)
        · 
          by_cases h245 : i < 19162
          · 
            by_cases h246 : i < 19157
            · 
              by_cases h247 : i < 19154
              · 
                by_cases h248 : i < 19152
                · exact nar_step_of_checkSlice sl224_ok i (by omega) (by change i < 19152; omega)
                · exact nar_step_of_checkSlice sl225_ok i (by omega) (by change i < 19154; omega)
              · 
                by_cases h249 : i < 19156
                · exact nar_step_of_checkSlice sl226_ok i (by omega) (by change i < 19156; omega)
                · exact nar_step_of_checkSlice sl227_ok i (by omega) (by change i < 19157; omega)
            · 
              by_cases h250 : i < 19159
              · 
                by_cases h251 : i < 19158
                · exact nar_step_of_checkSlice sl228_ok i (by omega) (by change i < 19158; omega)
                · exact nar_step_of_checkSlice sl229_ok i (by omega) (by change i < 19159; omega)
              · 
                by_cases h252 : i < 19160
                · exact nar_step_of_checkSlice sl230_ok i (by omega) (by change i < 19160; omega)
                · 
                  by_cases h253 : i < 19161
                  · exact nar_step_of_checkSlice sl231_ok i (by omega) (by change i < 19161; omega)
                  · exact nar_step_of_checkSlice sl232_ok i (by omega) (by change i < 19162; omega)
          · 
            by_cases h254 : i < 19167
            · 
              by_cases h255 : i < 19164
              · 
                by_cases h256 : i < 19163
                · exact nar_step_of_checkSlice sl233_ok i (by omega) (by change i < 19163; omega)
                · exact nar_step_of_checkSlice sl234_ok i (by omega) (by change i < 19164; omega)
              · 
                by_cases h257 : i < 19165
                · exact nar_step_of_checkSlice sl235_ok i (by omega) (by change i < 19165; omega)
                · 
                  by_cases h258 : i < 19166
                  · exact nar_step_of_checkSlice sl236_ok i (by omega) (by change i < 19166; omega)
                  · exact nar_step_of_checkSlice sl237_ok i (by omega) (by change i < 19167; omega)
            · 
              by_cases h259 : i < 19172
              · 
                by_cases h260 : i < 19169
                · exact nar_step_of_checkSlice sl238_ok i (by omega) (by change i < 19169; omega)
                · exact nar_step_of_checkSlice sl239_ok i (by omega) (by change i < 19172; omega)
              · 
                by_cases h261 : i < 19173
                · exact nar_step_of_checkSlice sl240_ok i (by omega) (by change i < 19173; omega)
                · 
                  by_cases h262 : i < 19174
                  · exact (by omega : 19173 = i) ▸ st_19173_ok
                  · exact nar_step_of_checkSlice sl241_ok i (by omega) (by change i < 19175; omega)
      · 
        by_cases h263 : i < 19209
        · 
          by_cases h264 : i < 19192
          · 
            by_cases h265 : i < 19182
            · 
              by_cases h266 : i < 19178
              · 
                by_cases h267 : i < 19176
                · exact nar_step_of_checkSlice sl242_ok i (by omega) (by change i < 19176; omega)
                · exact nar_step_of_checkSlice sl243_ok i (by omega) (by change i < 19178; omega)
              · 
                by_cases h268 : i < 19180
                · exact nar_step_of_checkSlice sl244_ok i (by omega) (by change i < 19180; omega)
                · exact nar_step_of_checkSlice sl245_ok i (by omega) (by change i < 19182; omega)
            · 
              by_cases h269 : i < 19185
              · 
                by_cases h270 : i < 19183
                · exact nar_step_of_checkSlice sl246_ok i (by omega) (by change i < 19183; omega)
                · exact nar_step_of_checkSlice sl247_ok i (by omega) (by change i < 19185; omega)
              · 
                by_cases h271 : i < 19188
                · exact nar_step_of_checkSlice sl248_ok i (by omega) (by change i < 19188; omega)
                · 
                  by_cases h272 : i < 19190
                  · exact nar_step_of_checkSlice sl249_ok i (by omega) (by change i < 19190; omega)
                  · exact nar_step_of_checkSlice sl250_ok i (by omega) (by change i < 19192; omega)
          · 
            by_cases h273 : i < 19201
            · 
              by_cases h274 : i < 19195
              · 
                by_cases h275 : i < 19194
                · exact nar_step_of_checkSlice sl251_ok i (by omega) (by change i < 19194; omega)
                · exact nar_step_of_checkSlice sl252_ok i (by omega) (by change i < 19195; omega)
              · 
                by_cases h276 : i < 19197
                · exact nar_step_of_checkSlice sl253_ok i (by omega) (by change i < 19197; omega)
                · 
                  by_cases h277 : i < 19199
                  · exact nar_step_of_checkSlice sl254_ok i (by omega) (by change i < 19199; omega)
                  · exact nar_step_of_checkSlice sl255_ok i (by omega) (by change i < 19201; omega)
            · 
              by_cases h278 : i < 19205
              · 
                by_cases h279 : i < 19203
                · exact nar_step_of_checkSlice sl256_ok i (by omega) (by change i < 19203; omega)
                · exact nar_step_of_checkSlice sl257_ok i (by omega) (by change i < 19205; omega)
              · 
                by_cases h280 : i < 19207
                · exact nar_step_of_checkSlice sl258_ok i (by omega) (by change i < 19207; omega)
                · 
                  by_cases h281 : i < 19208
                  · exact nar_step_of_checkSlice sl259_ok i (by omega) (by change i < 19208; omega)
                  · exact nar_step_of_checkSlice sl260_ok i (by omega) (by change i < 19209; omega)
        · 
          by_cases h282 : i < 19227
          · 
            by_cases h283 : i < 19217
            · 
              by_cases h284 : i < 19213
              · 
                by_cases h285 : i < 19211
                · exact nar_step_of_checkSlice sl261_ok i (by omega) (by change i < 19211; omega)
                · exact nar_step_of_checkSlice sl262_ok i (by omega) (by change i < 19213; omega)
              · 
                by_cases h286 : i < 19215
                · exact nar_step_of_checkSlice sl263_ok i (by omega) (by change i < 19215; omega)
                · exact nar_step_of_checkSlice sl264_ok i (by omega) (by change i < 19217; omega)
            · 
              by_cases h287 : i < 19222
              · 
                by_cases h288 : i < 19220
                · exact nar_step_of_checkSlice sl265_ok i (by omega) (by change i < 19220; omega)
                · exact nar_step_of_checkSlice sl266_ok i (by omega) (by change i < 19222; omega)
              · 
                by_cases h289 : i < 19224
                · exact nar_step_of_checkSlice sl267_ok i (by omega) (by change i < 19224; omega)
                · 
                  by_cases h290 : i < 19226
                  · exact nar_step_of_checkSlice sl268_ok i (by omega) (by change i < 19226; omega)
                  · exact nar_step_of_checkSlice sl269_ok i (by omega) (by change i < 19227; omega)
          · 
            by_cases h291 : i < 19232
            · 
              by_cases h292 : i < 19229
              · 
                by_cases h293 : i < 19228
                · exact nar_step_of_checkSlice sl270_ok i (by omega) (by change i < 19228; omega)
                · exact nar_step_of_checkSlice sl271_ok i (by omega) (by change i < 19229; omega)
              · 
                by_cases h294 : i < 19230
                · exact nar_step_of_checkSlice sl272_ok i (by omega) (by change i < 19230; omega)
                · 
                  by_cases h295 : i < 19231
                  · exact nar_step_of_checkSlice sl273_ok i (by omega) (by change i < 19231; omega)
                  · exact nar_step_of_checkSlice sl274_ok i (by omega) (by change i < 19232; omega)
            · 
              by_cases h296 : i < 19235
              · 
                by_cases h297 : i < 19234
                · exact nar_step_of_checkSlice sl275_ok i (by omega) (by change i < 19234; omega)
                · exact nar_step_of_checkSlice sl276_ok i (by omega) (by change i < 19235; omega)
              · 
                by_cases h298 : i < 19236
                · exact nar_step_of_checkSlice sl277_ok i (by omega) (by change i < 19236; omega)
                · 
                  by_cases h299 : i < 19237
                  · exact nar_step_of_checkSlice sl278_ok i (by omega) (by change i < 19237; omega)
                  · exact nar_step_of_checkSlice sl279_ok i (by omega) (by change i < 19238; omega)

end NarP43

end XYXAvoid
