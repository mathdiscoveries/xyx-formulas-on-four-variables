/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanUnavoidBase

import Mathlib.Tactic

/-!
# Pure-Kernel Joint-Unavoidability Certificate for Pair `(G3, G5)`

Pure-kernel verified two-sided factor-learning DAG (94 lemmas).
-/

@[expose] public section

namespace XYXAvoid

section certPairG3G5Cert

private abbrev F := false
private abbrev T := true
private abbrev E : BinMap (ℕ × ℕ) := BinMap.empty
private abbrev N := @BinMap.node (ℕ × ℕ)
private abbrev C := DT.cube
private abbrev O := DT.occ
private abbrev H := DT.hit
private abbrev BR := DT.branchR
private abbrev BL := DT.branchL

private def certPairG3G5Tbl : BinMap (ℕ × ℕ) :=
  (N (some (7,36)) (N (some (9,356)) (N (some (10,204)) (N (some (12,612)) (N (some (15,22164)) (N (some (14,2660)) (N (some (9,332)) E E) E) (N none (N (some (11,820)) E E) (N none (N (some (6,52)) E E) E))) (N none (N (some (19,313956)) (N (some (10,692)) E E) (N none (N (some (4,12)) E E) E)) (N none (N (some (12,2660)) E E) (N none (N (some (8,172)) E E) E)))) (N none (N (some (13,1684)) (N (some (16,51812)) (N (some (9,148)) E E) (N none (N (some (2,0)) E E) E)) (N none (N (some (12,1204)) E E) (N none (N (some (7,76)) E E) E))) (N none (N (some (23,6605412)) (N (some (10,660)) E E) (N none (N (some (5,20)) E E) E)) (N none (N (some (13,5780)) E E) (N none (N (some (8,52)) E E) E))))) (N none (N (some (11,660)) (N (some (14,4916)) (N (some (15,19044)) (N (some (9,308)) E E) (N none (N (some (1,0)) E E) E)) (N none (N (some (11,1684)) E E) (N none (N (some (6,36)) E E) E))) (N none (N (some (21,313956)) (N (some (10,820)) E E) (N none (N (some (5,10)) E E) E)) (N none (N (some (13,4916)) E E) (N none (N (some (8,76)) E E) E)))) (N none (N (some (12,3252)) (N (some (17,51812)) (N (some (10,716)) E E) (N none (N (some (3,4)) E E) E)) (N none (N (some (12,2452)) E E) (N none (N (some (7,20)) E E) E))) (N none (N (some (18,169620)) (N (some (11,716)) E E) (N none (N (some (6,44)) E E) E)) (N none (N (some (14,5300)) E E) (N none (N (some (8,100)) E E) E)))))) (N none (N (some (10,308)) (N (some (11,1428)) (N (some (14,13492)) (N (some (15,5780)) (N (some (9,180)) E E) E) (N none (N (some (11,404)) E E) (N none (N (some (6,20)) E E) E))) (N none (N (some (20,313956)) (N (some (10,180)) E E) (N none (N (some (4,4)) E E) E)) (N none (N (some (13,5300)) E E) (N none (N (some (8,204)) E E) E)))) (N none (N (some (12,2764)) (N (some (17,38548)) (N (some (9,100)) E E) (N none (N (some (3,2)) E E) E)) (N none (N (some (12,820)) E E) (N none (N (some (7,52)) E E) E))) (N none (N (some (24,6605412)) (N (some (10,612)) E E) (N none (N (some (5,4)) E E) E)) (N none (N (some (13,2660)) E E) (N none (N (some (8,148)) E E) E))))) (N none (N (some (11,1636)) (N (some (14,10644)) (N (some (16,38548)) (N (some (9,404)) E E) (N none (N (some (2,2)) E E) E)) (N none (N (some (11,612)) E E) (N none (N (some (7,44)) E E) E))) (N none (N (some (22,2411108)) (N (some (10,404)) E E) (N none (N (some (5,12)) E E) E)) (N none (N (some (13,2452)) E E) (N none (N (some (8,180)) E E) E)))) (N none (N (some (12,2868)) (N (some (18,51812)) (N (some (10,332)) E E) (N none (N (some (4,10)) E E) E)) (N none (N (some (12,1684)) E E) (N none (N (some (7,100)) E E) E))) (N none (N (some (16,19044)) (N (some (11,1204)) E E) (N none (N (some (6,12)) E E) E)) (N none (N (some (14,5780)) E E) (N none (N (some (9,204)) E E) E)))))))

private def certPairG3G5Slice0 : List (ℕ × ℕ × DT) := [
  (7, 36, (BL (C 0 1) (BR (C 0 3) (BL (C 0 3) (BL (BR (BR (BR (C 11 1) (BL (BL (C 0 1) (O 0 [F,T] [F] [T,F] [F,T,F] [6,2,9,5,6,5,0,0,7,6,0,0])) (O 1 [F] [T] [F,T] [T,F] [5,4,5,0,0,0,5,0,1,3,0,0]))) (C 7 2)) (BR (O 1 [F] [T] [F,T] [T,F] [4,3,4,8,8,0,4,0,0,2,8,0]) (C 10 1))) (C 0 1)))))),
  (9, 356, (BL (C 0 1) (O 1 [F] [T] [T,F] [F,T] [2,2,1,7,6,0,0,0,3,2,5,0]))),
  (10, 308, (BR (H 1 .rev 2) (BL (C 0 1) (BR (BR (BR (C 12 1) (O 1 [F] [T] [F,T] [T,F] [2,1,10,3,3,0,10,0,4,0,3,0])) (C 8 2)) (BR (BL (O 1 [F] [T] [F,T] [T,F] [0,2,0,4,4,0,0,0,5,1,4,0]) (BL (BR (BR (C 15 1) (C 0 6)) (O 1 [T] [F] [F,T] [T,F] [5,5,13,4,3,0,12,0,0,5,2,0])) (C 0 1))) (C 11 1)))))),
  (10, 204, (BR (C 8 1) (BL (C 0 1) (C 0 4)))),
  (11, 1636, (BR (BL (C 0 1) (BR (H 3 .id 4) (O 0 [F] [F,T] [T] [T,F] [1,2,2,2,9,5,11,0,10,0,0,0]))) (C 9 1))),
  (11, 660, (BR (BL (C 0 1) (BR (C 11 1) (BL (C 0 5) (BR (C 1 5) (BL (BR (O 0 [F] [T,F] [F,T] [T,F,F,T] [6,3,6,2,12,10,6,0,0,2,0,0]) (C 15 1)) (C 0 1)))))) (C 6 2))),
  (11, 1428, (BR (BL (C 0 1) (O 1 [F] [T] [T,F] [F,T] [2,4,1,3,8,0,0,0,5,4,7,0])) (H 1 .flipRev 3))),
  (12, 612, (BR (C 10 1) (BL (C 0 1) (BR (H 0 .id 8) (BL (H 0 .rev 0) (BR (BL (BR (BL (BR (C 18 1) (C 0 7)) (H 1 .rev 0)) (H 1 .id 10)) (C 0 1)) (C 14 1))))))),
  (12, 2868, (BL (C 0 1) (O 0 [T] [T,F] [F] [F,T] [9,3,3,3,0,6,2,0,1,8,0,0]))),
  (12, 3252, (BR (O 0 [T] [F] [T,F] [F,T] [2,4,2,1,6,0,2,0,7,3,0,0]) (C 10 1))),
  (12, 2764, (BR (C 7 2) (BL (C 0 1) (BR (BL (O 0 [T] [F,T] [F] [T,F] [11,9,8,7,0,3,0,0,0,11,0,0]) (H 3 .flip 0)) (C 12 1))))),
  (13, 1684, (BR (C 11 1) (O 1 [F] [T] [F,T] [T,F] [1,0,3,2,7,0,3,0,8,4,7,0]))),
  (14, 10644, (BR (BL (C 0 1) (BR (BR (C 15 1) (BL (O 0 [F] [T,F] [F,T] [T,F,F,T] [0,2,0,1,6,4,0,0,8,1,0,0]) (BL (BL (BL (C 0 1) (BL (BR (O 0 [F] [F,T] [T,F] [T,F,F,T] [6,0,18,0,3,3,5,0,8,5,0,0]) (BR (BR (BR (C 24 1) (C 0 9)) (H 6 .id 15)) (C 22 1))) (H 10 .flip 0))) (H 6 .rev 0)) (C 0 1)))) (C 11 2))) (H 8 .flipRev 3))),
  (14, 4916, (BR (H 4 .rev 4) (BL (C 0 1) (BR (H 10 .flip 5) (BR (BL (O 0 [F] [T,F] [T] [F,T] [0,0,2,1,4,7,4,0,4,0,0,0]) (BL (BL (BL (C 0 1) (BL (H 8 .flipRev 0) (BL (BL (H 3 .id 0) (BL (BL (BL (C 0 1) (BR (BR (C 27 1) (C 0 10)) (O 0 [T] [T,F] [F] [F,T] [25,3,3,3,0,6,2,0,1,24,0,0]))) (H 10 .rev 0)) (H 4 .flip 0))) (C 0 1)))) (H 2 .flipRev 0)) (C 0 1))) (C 15 1)))))),
  (14, 13492, (BR (BL (C 0 1) (BR (H 9 .flip 5) (BL (BR (BL (H 0 .id 0) (BR (BR (C 19 1) (BR (BR (H 0 .rev 17) (C 0 8)) (H 9 .id 11))) (BR (C 16 2) (BR (BL (O 0 [T] [T,F] [F,T,F,T] [F] [8,17,1,6,3,3,13,0,0,0,0,0]) (BL (BL (H 9 .flipRev 0) (BL (C 0 8) (H 0 .flip 0))) (C 0 1))) (C 20 1))))) (H 0 .flipRev 12)) (H 9 .rev 0)))) (C 12 1))),
  (15, 22164, (O 0 [F] [T,F] [F,T,F,T] [T] [3,0,1,4,4,7,1,0,6,2,0,0])),
  (16, 19044, (O 0 [T,F] [F] [F,T] [F,T,F] [6,2,6,1,0,0,4,0,8,8,0,0])),
  (18, 169620, (BR (BL (C 0 1) (BR (BR (C 19 1) (BL (BL (H 0 .id 0) (BL (H 5 .rev 0) (BL (BL (H 11 .rev 0) (BL (BL (BL (C 0 1) (BL (BL (H 0 .id 0) (BL (BL (BL (C 0 1) (BR (BR (H 0 .rev 30) (BR (H 5 .id 27) (BR (C 0 13) (C 36 1)))) (BR (O 0 [F] [T] [T,F] [F,T] [2,4,1,3,10,8,0,0,31,4,0,0]) (C 34 1)))) (C 0 2)) (H 14 .flip 0))) (H 9 .rev 0))) (H 15 .rev 0)) (H 0 .flip 0))) (C 0 1)))) (BL (O 0 [F] [T] [F,T] [T,F] [4,3,6,5,10,12,6,0,0,2,0,0]) (C 0 1)))) (C 15 2))) (H 14 .id 5))),
  (24, 6605412, (BR (BL (C 0 1) (BR (C 24 1) (BL (H 0 .rev 0) (BR (BL (BR (H 7 .id 19) (BL (BR (BL (C 0 1) (BR (BL (BR (C 34 1) (BL (H 7 .id 0) (BR (H 16 .id 23) (BL (BR (BL (BR (BL (C 0 1) (BR (C 42 1) (BL (H 16 .rev 0) (BR (BL (C 0 16) (C 0 1)) (H 10 .flipRev 35))))) (H 6 .id 32)) (C 0 2)) (C 38 1)) (H 8 .flip 0))))) (H 4 .rev 0)) (C 29 2))) (H 8 .flipRev 21)) (H 1 .rev 0))) (C 0 1)) (H 4 .id 18))))) (H 1 .id 16))),
  (23, 6605412, (BR (H 18 .id 0) (C 21 1))),
  (22, 2411108, (BR (H 0 .id 16) (H 19 .id 0))),
  (21, 313956, (BR (C 19 1) (H 20 .id 0))),
  (20, 313956, (BR (H 21 .id 0) (H 12 .id 7))),
  (19, 313956, (BR (H 22 .id 0) (H 10 .flipRev 8))),
  (18, 51812, (BR (C 16 1) (H 23 .id 0))),
  (17, 51812, (BR (H 24 .id 0) (H 6 .id 7))),
  (17, 38548, (BR (H 0 .rev 11) (H 17 .id 0))),
  (16, 51812, (BR (H 25 .id 0) (C 14 1))),
  (16, 38548, (BR (H 26 .id 0) (H 9 .id 5))),
  (15, 19044, (BR (H 16 .id 0) (H 27 .id 0))),
  (15, 5780, (BR (C 13 1) (H 28 .id 0))),
  (14, 2660, (BR (C 12 1) (H 29 .id 0))),
  (14, 5780, (BR (H 30 .id 0) (H 15 .id 0))),
  (14, 5300, (BR (H 30 .rev 0) (C 9 2))),
  (13, 2660, (BR (H 31 .id 0) (C 8 2))),
  (13, 5780, (BR (H 32 .id 0) (H 0 .flipRev 7))),
  (13, 2452, (BR (H 31 .rev 0) (H 12 .id 0))),
  (13, 4916, (BR (H 13 .id 0) (H 3 .flip 4))),
  (13, 5300, (BR (H 33 .id 0) (H 14 .id 0))),
  (12, 2660, (BR (H 34 .id 0) (H 8 .flipRev 1))),
  (12, 1684, (BR (H 11 .id 0) (H 35 .id 0))),
  (12, 2452, (BR (H 36 .id 0) (H 10 .flipRev 1))),
  (12, 820, (BR (C 10 1) (H 37 .id 0))),
  (12, 1204, (BR (H 0 .rev 6) (H 38 .id 0))),
  (11, 612, (BR (H 7 .id 0) (H 39 .id 0)))
]

private theorem certPairG3G5Slice0_ok :
    checkSlice [G3_mask, G5_mask] certPairG3G5Tbl 0 certPairG3G5Slice0 = true := rfl

private def certPairG3G5Slice1 : List (ℕ × ℕ × DT) := [
  (11, 1684, (BR (H 40 .id 0) (C 9 1))),
  (11, 404, (BR (C 9 1) (H 41 .id 0))),
  (11, 820, (BR (H 42 .id 0) (H 8 .id 0))),
  (11, 1204, (BR (H 43 .id 0) (H 9 .id 0))),
  (11, 716, (BR (H 42 .rev 0) (H 10 .id 0))),
  (10, 612, (BR (H 44 .id 0) (H 4 .id 0))),
  (10, 660, (BR (H 5 .id 0) (H 45 .id 0))),
  (10, 404, (BR (H 46 .id 0) (H 6 .id 0))),
  (10, 820, (BR (H 47 .id 0) (C 8 1))),
  (10, 180, (BR (C 8 1) (H 48 .id 0))),
  (10, 692, (BR (C 5 2) (H 45 .flipRev 0))),
  (10, 332, (BR (H 46 .rev 0) (C 5 2))),
  (10, 716, (BR (H 49 .id 0) (H 4 .flipRev 0))),
  (9, 100, (BR (C 7 1) (H 50 .id 0))),
  (9, 148, (BR (H 0 .rev 3) (H 51 .id 0))),
  (9, 404, (BR (H 52 .id 0) (C 7 1))),
  (9, 308, (BR (H 2 .id 0) (H 53 .id 0))),
  (9, 180, (BR (H 54 .id 0) (H 55 .id 0))),
  (9, 332, (BR (H 56 .id 0) (H 53 .flipRev 0))),
  (9, 204, (BR (H 3 .id 0) (H 57 .id 0))),
  (8, 100, (BR (H 58 .id 0) (H 1 .id 0))),
  (8, 148, (BR (H 59 .id 0) (H 60 .id 0))),
  (8, 52, (BR (C 6 1) (H 61 .id 0))),
  (8, 180, (BR (H 62 .id 0) (H 0 .flipRev 2))),
  (8, 76, (BR (H 58 .rev 0) (H 63 .id 0))),
  (8, 204, (BR (H 64 .id 0) (C 6 1))),
  (8, 172, (BR (C 3 2) (H 60 .flipRev 0))),
  (7, 100, (BR (H 65 .id 0) (C 5 1))),
  (7, 20, (BR (C 5 1) (H 66 .id 0))),
  (7, 52, (BR (H 67 .id 0) (H 68 .id 0))),
  (7, 76, (BR (H 69 .id 0) (H 70 .id 0))),
  (7, 44, (BR (H 67 .rev 0) (H 71 .id 0))),
  (6, 36, (BR (H 0 .id 0) (H 72 .id 0))),
  (6, 20, (BR (H 73 .id 0) (C 1 2))),
  (6, 52, (BR (H 74 .id 0) (C 4 1))),
  (6, 12, (BR (C 4 1) (H 75 .id 0))),
  (6, 44, (BR (H 76 .id 0) (H 72 .flipRev 0))),
  (5, 4, (BR (C 3 1) (H 77 .id 0))),
  (5, 20, (BR (H 78 .id 0) (H 79 .id 0))),
  (5, 12, (BR (H 80 .id 0) (H 81 .id 0))),
  (5, 10, (BR (H 78 .rev 0) (C 0 2))),
  (4, 4, (BR (H 82 .id 0) (H 83 .id 0))),
  (4, 12, (BR (H 84 .id 0) (C 2 1))),
  (4, 10, (BR (H 85 .id 0) (H 83 .flipRev 0))),
  (3, 4, (BR (H 86 .id 0) (H 87 .id 0)))
]

private theorem certPairG3G5Slice1_ok :
    checkSlice [G3_mask, G5_mask] certPairG3G5Tbl 45 certPairG3G5Slice1 = true := rfl

private def certPairG3G5Slice2 : List (ℕ × ℕ × DT) := [
  (3, 2, (BR (H 86 .rev 0) (H 88 .id 0))),
  (2, 0, (BR (C 0 1) (H 89 .id 0))),
  (2, 2, (BR (H 90 .id 0) (H 89 .flipRev 0))),
  (1, 0, (BR (H 91 .id 0) (H 92 .id 0)))
]

private theorem certPairG3G5Slice2_ok :
    checkSlice [G3_mask, G5_mask] certPairG3G5Tbl 90 certPairG3G5Slice2 = true := rfl

theorem certPairG3G5_dead_false : DeadAny [G3_mask, G5_mask] [false] := by
  have hall : ∀ i < 94, ∀ len bits, certPairG3G5Tbl.get i = some (len, bits) →
      DeadAny [G3_mask, G5_mask] (decodeBits len bits) := by
    apply deadAny_of_idx_lt [G3_mask, G5_mask] certPairG3G5Tbl 94
    intro i hi
    by_cases h0 : i < 45
    · exact hstep_of_checkSlice certPairG3G5Slice0_ok i (by omega) h0
    by_cases h1 : i < 90
    · exact hstep_of_checkSlice certPairG3G5Slice1_ok i (by omega) h1
    · exact hstep_of_checkSlice certPairG3G5Slice2_ok i (by omega) hi
  have hget : certPairG3G5Tbl.get 93 = some (1, 0) := rfl
  exact hall 93 (by omega) 1 0 hget

theorem pair_G3_G5_unavoidable : ∀ W : ℕ → Bool, OccursDigraphInf (maskToDigraph G3_mask) W ∨ OccursDigraphInf (maskToDigraph G5_mask) W :=
  fun W => by rcases occursAnyInf_of_deadAny_false certPairG3G5_dead_false W with ⟨m, hm, ho⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl; exact Or.inl ho; exact Or.inr ho

end certPairG3G5Cert

end XYXAvoid
