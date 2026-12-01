/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanUnavoidBase

import Mathlib.Tactic

/-!
# Pure-Kernel Joint-Unavoidability Certificate for Pair `(G5, S10)`

Pure-kernel verified two-sided factor-learning DAG (194 lemmas).
-/

@[expose] public section

namespace XYXAvoid

section certPairG5S10Cert

private abbrev F := false
private abbrev T := true
private abbrev E : BinMap (ℕ × ℕ) := BinMap.empty
private abbrev N := @BinMap.node (ℕ × ℕ)
private abbrev C := DT.cube
private abbrev O := DT.occ
private abbrev H := DT.hit
private abbrev BR := DT.branchR
private abbrev BL := DT.branchL

private def certPairG5S10Tbl : BinMap (ℕ × ℕ) :=
  (N (some (8,36)) (N (some (9,420)) (N (some (10,308)) (N (some (12,1188)) (N (some (15,22164)) (N (some (26,19287204)) (N (some (21,313956)) (N (some (13,2452)) E E) (N none (N (some (2,0)) E E) E)) (N none (N (some (17,51812)) E E) (N none (N (some (9,308)) E E) E))) (N none (N (some (23,2511460)) (N (some (15,12948)) E E) (N none (N (some (7,76)) E E) E)) (N none (N (some (19,313956)) E E) (N none (N (some (11,820)) E E) E)))) (N none (N (some (23,2411108)) (N (some (22,2411108)) (N (some (14,5780)) E E) (N none (N (some (5,20)) E E) E)) (N none (N (some (18,51812)) E E) (N none (N (some (10,180)) E E) E))) (N none (N (some (25,19288676)) (N (some (16,51812)) E E) (N none (N (some (8,180)) E E) E)) (N none (N (some (20,313956)) E E) (N none (N (some (12,2452)) E E) E))))) (N none (N (some (13,1684)) (N (some (24,10898596)) (N (some (21,412836)) (N (some (13,4708)) E E) (N none (N (some (4,12)) E E) E)) (N none (N (some (17,19620)) E E) (N none (N (some (9,164)) E E) E))) (N none (N (some (24,2511460)) (N (some (15,19620)) E E) (N none (N (some (7,36)) E E) E)) (N none (N (some (19,412836)) E E) (N none (N (some (11,612)) E E) E)))) (N none (N (some (19,78436)) (N (some (22,2509988)) (N (some (14,4708)) E E) (N none (N (some (6,52)) E E) E)) (N none (N (some (18,150692)) E E) (N none (N (some (10,612)) E E) E))) (N none (N (some (27,77155492)) (N (some (16,19620)) E E) (N none (N (some (8,164)) E E) E)) (N none (N (some (20,412836)) E E) (N none (N (some (12,612)) E E) E)))))) (N none (N (some (11,1636)) (N (some (14,4916)) (N (some (24,6605412)) (N (some (21,414308)) (N (some (13,4756)) E E) (N none (N (some (3,4)) E E) E)) (N none (N (some (17,21092)) E E) (N none (N (some (9,148)) E E) E))) (N none (N (some (23,2509988)) (N (some (15,12900)) E E) (N none (N (some (7,20)) E E) E)) (N none (N (some (19,414308)) E E) (N none (N (some (11,1684)) E E) E)))) (N none (N (some (21,609444)) (N (some (22,2511460)) (N (some (14,2660)) E E) (N none (N (some (6,44)) E E) E)) (N none (N (some (18,152164)) E E) (N none (N (some (10,404)) E E) E))) (N none (N (some (25,19287204)) (N (some (16,12900)) E E) (N none (N (some (8,148)) E E) E)) (N none (N (some (20,414308)) E E) (N none (N (some (12,660)) E E) E))))) (N none (N (some (12,3252)) (N (some (23,6632084)) (N (some (22,2437780)) (N (some (14,5300)) E E) (N none (N (some (5,10)) E E) E)) (N none (N (some (18,76180)) E E) (N none (N (some (10,332)) E E) E))) (N none (N (some (24,2509988)) (N (some (16,38548)) E E) (N none (N (some (8,204)) E E) E)) (N none (N (some (20,338324)) E E) (N none (N (some (12,1204)) E E) E)))) (N none (N (some (18,169620)) (N (some (23,6605412)) (N (some (15,10644)) E E) (N none (N (some (6,36)) E E) E)) (N none (N (some (19,338324)) E E) (N none (N (some (11,716)) E E) E))) (N none (N (some (26,52843108)) (N (some (17,38548)) E E) (N none (N (some (9,332)) E E) E)) (N none (N (some (21,340628)) (N (some (1,0)) E E) E) (N none (N (some (13,5300)) E E) E))))))) (N none (N (some (9,356)) (N (some (11,1428)) (N (some (14,13492)) (N (some (25,26528356)) (N (some (21,340580)) (N (some (13,5780)) E E) (N none (N (some (3,2)) E E) E)) (N none (N (some (17,78436)) E E) (N none (N (some (9,404)) E E) E))) (N none (N (some (23,1658020)) (N (some (15,19044)) E E) (N none (N (some (7,52)) E E) E)) (N none (N (some (19,340580)) E E) (N none (N (some (11,404)) E E) E)))) (N none (N (some (23,6632036)) (N (some (22,2437732)) (N (some (14,12948)) E E) (N none (N (some (5,4)) E E) E)) (N none (N (some (18,78436)) E E) (N none (N (some (10,820)) E E) E))) (N none (N (some (25,10046628)) (N (some (16,19044)) E E) (N none (N (some (8,52)) E E) E)) (N none (N (some (20,340580)) E E) (N none (N (some (12,1684)) E E) E))))) (N none (N (some (12,2764)) (N (some (23,5450132)) (N (some (22,1255828)) (N (some (13,3236)) E E) (N none (N (some (4,4)) E E) E)) (N none (N (some (18,207252)) E E) (N none (N (some (10,716)) E E) E))) (N none (N (some (24,10046628)) (N (some (16,10644)) E E) (N none (N (some (8,172)) E E) E)) (N none (N (some (20,207252)) E E) (N none (N (some (11,1188)) E E) E)))) (N none (N (some (19,150692)) (N (some (23,1362532)) (N (some (14,3236)) E E) (N none (N (some (6,20)) E E) E)) (N none (N (some (19,207252)) E E) (N none (N (some (10,164)) E E) E))) (N none (N (some (26,43305572)) (N (some (17,76180)) E E) (N none (N (some (9,204)) E E) E)) (N none (N (some (21,1255828)) E E) (N none (N (some (12,3236)) E E) E)))))) (N none (N (some (10,204)) (N (some (14,4756)) (N (some (24,10900068)) (N (some (21,1658020)) (N (some (13,2660)) E E) (N none (N (some (4,10)) E E) E)) (N none (N (some (17,85156)) E E) (N none (N (some (9,100)) E E) E))) (N none (N (some (24,9751140)) (N (some (15,21092)) E E) (N none (N (some (7,100)) E E) E)) (N none (N (some (19,85156)) E E) (N none (N (some (11,660)) E E) E)))) (N none (N (some (20,862612)) (N (some (22,1658020)) (N (some (14,12900)) E E) (N none (N (some (6,12)) E E) E)) (N none (N (some (18,85156)) E E) (N none (N (some (10,660)) E E) E))) (N none (N (some (26,10046628)) (N (some (16,21092)) E E) (N none (N (some (8,100)) E E) E)) (N none (N (some (20,609444)) E E) (N none (N (some (12,2660)) E E) E))))) (N none (N (some (12,2868)) (N (some (23,2437780)) (N (some (22,1362532)) (N (some (14,10644)) E E) (N none (N (some (5,12)) E E) E)) (N none (N (some (18,78484)) E E) (N none (N (some (10,692)) E E) E))) (N none (N (some (25,9751140)) (N (some (16,12948)) E E) (N none (N (some (8,76)) E E) E)) (N none (N (some (20,340628)) E E) (N none (N (some (12,820)) E E) E)))) (N none (N (some (17,84580)) (N (some (23,2437732)) (N (some (15,5780)) E E) (N none (N (some (7,44)) E E) E)) (N none (N (some (19,340628)) E E) (N none (N (some (11,1204)) E E) E))) (N none (N (some (26,52841636)) (N (some (17,78484)) E E) (N none (N (some (9,180)) E E) E)) (N none (N (some (21,1362532)) (N (some (2,2)) E E) E) (N none (N (some (13,4916)) E E) E))))))))

private def certPairG5S10Slice0 : List (ℕ × ℕ × DT) := [
  (8, 36, (BR (C 6 1) (C 0 3))),
  (9, 420, (BR (BL (C 0 1) (BL (C 0 3) (BL (O 0 [F] [T] [F,T] [T,F] [4,3,4,8,8,0,4,0,0,2,8,0]) (C 0 1)))) (C 7 1))),
  (9, 356, (BL (C 0 1) (O 0 [F] [T] [T,F] [F,T] [2,2,1,7,6,0,0,0,3,2,5,0]))),
  (10, 308, (BR (H 2 .rev 2) (BL (C 0 1) (BR (BR (BR (C 12 1) (O 0 [F] [T] [F,T] [T,F] [2,1,10,3,3,0,10,0,4,0,3,0])) (C 8 2)) (BR (BL (O 0 [F] [T] [F,T] [T,F] [0,2,0,4,4,0,0,0,5,1,4,0]) (BL (BR (BR (C 15 1) (C 0 6)) (O 0 [T] [F] [F,T] [T,F] [5,5,13,4,3,0,12,0,0,5,2,0])) (C 0 1))) (C 11 1)))))),
  (10, 204, (BR (C 8 1) (BL (C 0 1) (C 0 4)))),
  (11, 1636, (BR (BL (C 0 1) (BR (H 4 .id 4) (O 0 [F] [T] [T,F] [F,T] [2,2,1,11,10,0,0,0,3,2,9,0]))) (C 9 1))),
  (11, 1428, (BR (BL (C 0 1) (O 0 [F] [T] [T,F] [F,T] [2,4,1,3,8,0,0,0,5,4,7,0])) (H 2 .flipRev 3))),
  (12, 1188, (BL (C 0 1) (BL (C 0 3) (BL (O 1 [F] [F,T] [T,F] [F,T,F] [3,4,3,4,0,7,2,0,5,0,4,7]) (C 0 1))))),
  (12, 2868, (BL (C 0 1) (O 0 [T] [F] [F,T] [T,F] [3,3,9,2,1,0,8,0,4,3,0,0]))),
  (12, 3252, (BR (O 0 [T] [F] [T,F] [F,T] [2,4,2,1,6,0,2,0,7,3,6,0]) (C 10 1))),
  (12, 2764, (BR (C 7 2) (BL (C 0 1) (BR (BL (O 0 [T] [F] [T,F] [F,T] [9,8,11,0,0,0,11,0,1,7,0,0]) (H 4 .flip 0)) (C 12 1))))),
  (13, 1684, (BR (C 11 1) (O 0 [F] [T] [F,T] [T,F] [1,0,3,2,7,0,3,0,8,4,7,0]))),
  (14, 4756, (BR (H 7 .rev 3) (C 0 5))),
  (14, 4916, (BR (H 5 .rev 4) (BL (C 0 1) (BR (H 10 .flip 5) (BR (BL (O 0 [F] [T] [F,T] [T,F] [0,2,0,4,4,0,0,0,5,1,4,0]) (BL (BL (BL (C 0 1) (BL (H 8 .flipRev 0) (BL (BL (H 4 .id 0) (BL (BL (BL (C 0 1) (BR (BR (C 27 1) (C 0 10)) (O 0 [T] [F] [F,T] [T,F] [3,3,25,2,1,0,24,0,4,3,0,0]))) (H 10 .rev 0)) (H 5 .flip 0))) (C 0 1)))) (H 3 .flipRev 0)) (C 0 1))) (C 15 1)))))),
  (14, 13492, (BR (BL (C 0 1) (BR (H 9 .flip 5) (BL (BR (BL (H 1 .id 0) (BR (BR (C 19 1) (BR (BR (H 1 .rev 15) (C 0 8)) (H 9 .id 11))) (BR (C 16 2) (BR (BL (O 0 [T] [F] [T,F] [F,T,F,T] [1,8,17,0,2,0,6,0,3,13,0,0]) (BL (BL (H 9 .flipRev 0) (BL (C 0 8) (H 1 .flip 0))) (C 0 1))) (C 20 1))))) (H 1 .flipRev 10)) (H 9 .rev 0)))) (C 12 1))),
  (15, 22164, (O 0 [F] [T] [T,F] [F,T,F,T] [1,3,0,2,9,0,4,0,4,1,6,0])),
  (17, 84580, (BL (C 0 1) (BR (O 0 [F,T] [F] [F,T,F] [T,F] [2,9,5,1,1,0,11,0,9,3,0,0]) (BR (O 0 [F] [T] [F,T] [T,F] [2,1,2,10,15,0,2,0,5,0,15,0]) (C 17 1))))),
  (18, 169620, (BR (BL (C 0 1) (BR (BR (C 19 1) (BL (BL (H 7 .id 0) (BR (BR (H 7 .rev 14) (BL (BL (H 12 .id 0) (C 0 2)) (BL (BL (H 11 .rev 0) (BL (BL (BL (C 0 1) (BL (BL (H 1 .id 0) (BL (BL (BL (C 0 1) (BR (BR (H 12 .rev 25) (C 33 2)) (BR (C 0 13) (C 36 1)))) (C 0 2)) (H 14 .flip 0))) (H 9 .rev 0))) (H 15 .rev 0)) (H 1 .flip 0))) (C 0 1)))) (BR (O 0 [F] [T] [T,F] [F,T] [1,1,3,0,12,0,2,0,20,1,11,0]) (C 23 1)))) (BL (O 0 [F] [T] [F,T] [T,F] [4,3,6,5,10,0,6,0,0,2,10,0]) (C 0 1)))) (C 15 2))) (H 14 .id 5))),
  (19, 150692, (BR (H 0 .id 12) (BL (C 0 1) (BR (BL (C 0 3) (BR (BL (BR (C 23 1) (BL (BR (H 7 .id 16) (BL (C 0 1) (BR (BL (BR (BR (C 30 1) (BR (BL (BL (C 0 1) (BR (BR (C 35 1) (C 2 12)) (BR (BR (BR (C 37 1) (O 1 [F] [T,F] [T,F,F,T] [F,T,F,F,T] [2,9,8,0,13,0,10,0,10,0,2,26])) (C 33 2)) (H 8 .flipRev 26)))) (BL (C 0 12) (H 8 .flip 0))) (H 10 .flipRev 22))) (H 6 .id 21)) (H 5 .rev 0)) (C 27 1)))) (H 2 .rev 0))) (C 0 1)) (C 18 2))) (H 1 .id 13))))),
  (19, 78436, (BR (C 17 1) (BL (C 0 1) (C 0 7)))),
  (20, 862612, (BR (O 0 [F] [T] [F,T] [T,F] [1,0,3,2,16,0,3,0,6,8,16,0]) (C 18 1))),
  (21, 609444, (O 0 [F,T] [F] [F,T,F] [T,F] [1,4,9,0,0,0,1,0,13,7,2,0])),
  (23, 6632036, (BR (BL (C 0 1) (BR (BR (C 24 1) (BR (BL (O 1 [F] [F,T] [T,F,F,T] [T,F,F,T,F] [2,0,0,0,13,6,15,0,11,0,1,15]) (BL (C 0 7) (C 0 1))) (H 10 .flipRev 16))) (H 6 .id 15))) (C 21 1))),
  (23, 2411108, (BR (H 0 .id 16) (BL (C 0 1) (O 1 [F] [T,F] [T,F,F,T] [F,T,F,F,T] [2,18,17,0,10,0,7,0,7,0,11,2])))),
  (23, 2437780, (BR (H 21 .rev 3) (BL (C 0 1) (BR (BL (H 12 .rev 0) (BR (BL (BR (C 27 1) (BL (BR (H 12 .id 18) (BL (C 0 1) (BR (BL (BR (BL (H 16 .id 0) (BR (C 35 1) (BL (BR (BL (BR (H 16 .rev 25) (C 0 14)) (C 0 2)) (H 10 .flipRev 28)) (H 8 .flip 0)))) (H 6 .id 25)) (H 10 .flip 0)) (C 31 1)))) (H 6 .rev 0))) (C 0 1)) (C 22 2))) (H 20 .id 6))))),
  (23, 6632084, (BR (BL (C 0 1) (BR (BL (H 12 .rev 0) (BR (C 25 1) (BL (BR (BL (BL (C 0 1) (BL (BL (H 16 .id 0) (BL (BL (BL (C 0 1) (BL (H 24 .rev 0) (BL (BL (BL (C 0 1) (BL (BR (O 0 [T,F] [F] [F,T,F] [F,T] [5,5,1,0,38,0,16,0,18,3,0,0]) (BR (BR (BR (C 43 1) (C 19 9)) (C 39 2)) (H 8 .flipRev 32))) (H 10 .flip 0))) (H 6 .rev 0)) (C 0 1)))) (C 0 2)) (H 8 .flip 0))) (H 10 .flip 0))) (H 6 .rev 0)) (H 10 .flipRev 18)) (C 0 1)))) (H 6 .id 15))) (C 21 1))),
  (23, 5450132, (BR (BL (C 0 1) (BR (BR (C 24 1) (C 0 9)) (C 20 2))) (H 8 .flipRev 12))),
  (24, 10898596, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 26 1) (O 1 [F] [T,F] [T,F,F,T] [F,T,F,F,T] [3,3,2,1,7,13,4,0,4,0,8,15]))) (C 21 2))) (H 8 .flipRev 13))),
  (24, 10900068, (BR (BL (C 0 1) (BR (BR (C 25 1) (O 1 [F] [T,F] [T,F,F,T] [F,T,F,F,T] [2,9,8,0,13,0,10,0,10,0,2,14])) (C 21 2))) (H 8 .flipRev 13))),
  (24, 6605412, (BR (BL (C 0 1) (BR (C 24 1) (BL (H 23 .rev 0) (BR (BL (BR (H 22 .rev 8) (BL (BR (BL (C 0 1) (BR (BL (BR (C 34 1) (BL (H 22 .id 0) (BL (BL (BL (C 0 1) (BR (BR (H 27 .rev 19) (H 16 .id 26)) (BR (BR (BR (C 42 1) (BR (BL (BL (H 27 .id 0) (H 16 .rev 0)) (BL (C 0 16) (C 0 1))) (H 10 .flipRev 34))) (H 6 .id 33)) (C 40 1)))) (C 0 2)) (H 8 .flip 0)))) (H 5 .rev 0)) (C 29 2))) (H 8 .flipRev 21)) (H 2 .rev 0))) (C 0 1)) (H 5 .id 18))))) (H 2 .id 16))),
  (25, 26528356, (BR (BL (C 0 1) (BR (BR (C 26 1) (C 2 9)) (H 6 .id 17))) (C 23 1))),
  (26, 19287204, (BR (H 0 .id 19) (BL (C 0 1) (BR (BL (C 0 3) (BR (BL (BR (C 30 1) (BL (BR (H 7 .id 23) (BL (C 0 1) (BR (BL (BR (BR (C 37 1) (BR (BR (BR (C 40 1) (BR (H 18 .id 25) (BR (BR (BR (C 44 1) (BR (BR (BR (C 47 1) (BL (BL (C 0 1) (BR (BR (H 0 .id 46) (BR (BR (BR (C 54 1) (C 0 19)) (C 50 2)) (H 1 .id 46))) (BR (C 33 7) (C 51 1)))) (BL (BL (BL (C 0 1) (BR (BR (H 0 .id 48) (BR (BR (BR (C 56 1) (BR (H 7 .id 48) (BR (C 4 19) (C 58 1)))) (C 52 2)) (H 1 .id 48))) (BR (C 35 7) (C 53 1)))) (C 0 2)) (H 8 .flip 0)))) (H 27 .id 25)) (H 5 .id 37))) (H 2 .id 37)) (C 42 1)))) (H 28 .id 18)) (H 10 .flipRev 29))) (H 6 .id 28)) (H 5 .rev 0)) (C 34 1)))) (H 2 .rev 0))) (C 0 1)) (C 25 2))) (H 1 .id 20))))),
  (26, 52841636, (BR (C 6 7) (C 24 1))),
  (26, 52843108, (BR (BL (C 0 1) (BR (BR (C 27 1) (BR (BR (BR (C 30 1) (BR (H 31 .id 8) (H 32 .id 8))) (H 27 .id 8)) (H 5 .id 20))) (H 2 .id 20))) (C 24 1))),
  (26, 43305572, (BR (O 0 [F,T] [F] [F,T,F] [T,F] [1,8,4,0,0,0,19,0,17,2,6,0]) (H 20 .id 7))),
  (27, 77155492, (BL (C 0 1) (BL (C 0 3) (BL (BL (BL (C 0 1) (BL (BL (H 28 .id 0) (BL (BL (BL (C 0 1) (BR (BR (H 0 .id 31) (BR (BR (BR (C 39 1) (BR (H 7 .id 31) (BR (BR (BR (C 43 1) (BR (BL (BL (H 18 .id 0) (H 16 .rev 0)) (BL (BL (BL (C 0 1) (BL (BL (H 23 .id 0) (BL (BL (BL (C 0 1) (BL (BL (BL (C 0 1) (BL (C 0 3) (BL (BL (BL (C 0 1) (C 0 21)) (H 2 .rev 0)) (C 0 1)))) (H 34 .rev 0)) (H 30 .rev 0))) (C 0 2)) (H 8 .flip 0))) (H 10 .flip 0))) (H 6 .rev 0)) (C 0 1))) (H 10 .flipRev 35))) (H 6 .id 34)) (C 41 1)))) (C 35 2)) (H 1 .id 31))) (BR (O 1 [F] [T,F] [T,F,F,T] [F,T,F,F,T] [4,11,10,0,3,30,0,0,0,0,4,16]) (C 36 1)))) (C 0 2)) (H 8 .flip 0))) (H 5 .rev 0))) (H 2 .rev 0)) (C 0 1))))),
  (26, 10046628, (BR (C 24 1) (H 35 .id 0))),
  (25, 19287204, (BR (H 31 .id 0) (H 32 .id 0))),
  (25, 10046628, (BR (H 36 .id 0) (H 26 .id 3))),
  (25, 19288676, (BR (H 18 .id 7) (H 33 .id 0))),
  (25, 9751140, (BR (H 36 .rev 0) (H 34 .id 0))),
  (24, 2509988, (BR (C 22 1) (H 37 .id 0))),
  (24, 10046628, (BR (H 38 .id 0) (H 10 .flipRev 13))),
  (24, 2511460, (BR (C 22 1) (H 39 .id 0))),
  (24, 9751140, (BR (H 40 .id 0) (H 30 .id 0)))
]

private theorem certPairG5S10Slice0_ok :
    checkSlice [G5_mask, S10_mask] certPairG5S10Tbl 0 certPairG5S10Slice0 = true := rfl

private def certPairG5S10Slice1 : List (ℕ × ℕ × DT) := [
  (23, 2509988, (BR (H 41 .id 0) (H 27 .id 0))),
  (23, 1658020, (BR (C 21 1) (H 42 .id 0))),
  (23, 2511460, (BR (H 43 .id 0) (H 28 .id 0))),
  (23, 2437732, (BR (H 41 .rev 0) (H 16 .id 7))),
  (23, 6605412, (BR (H 29 .id 0) (C 21 1))),
  (23, 1362532, (BR (C 21 1) (H 44 .id 0))),
  (22, 2509988, (BR (H 45 .id 0) (H 5 .id 12))),
  (22, 1658020, (BR (H 46 .id 0) (H 6 .id 12))),
  (22, 2511460, (BR (H 47 .id 0) (H 10 .flipRev 11))),
  (22, 2437732, (BR (H 48 .id 0) (H 22 .id 0))),
  (22, 2411108, (BR (H 23 .id 0) (H 49 .id 0))),
  (22, 1362532, (BR (H 50 .id 0) (C 17 2))),
  (22, 2437780, (BR (H 24 .id 0) (H 25 .id 0))),
  (22, 1255828, (BR (H 50 .rev 0) (H 26 .id 0))),
  (21, 412836, (BR (C 19 1) (H 51 .id 0))),
  (21, 1658020, (BR (H 52 .id 0) (C 19 1))),
  (21, 414308, (BR (C 19 1) (H 53 .id 0))),
  (21, 340580, (BR (C 19 1) (H 54 .id 0))),
  (21, 313956, (BR (C 19 1) (H 55 .id 0))),
  (21, 1362532, (BR (H 56 .id 0) (H 8 .flipRev 10))),
  (21, 340628, (BR (C 19 1) (H 57 .id 0))),
  (21, 1255828, (BR (H 58 .id 0) (H 10 .flipRev 10))),
  (20, 412836, (BR (H 59 .id 0) (H 2 .id 12))),
  (20, 609444, (BR (H 21 .id 0) (H 60 .id 0))),
  (20, 414308, (BR (H 61 .id 0) (H 6 .id 10))),
  (20, 340580, (BR (H 62 .id 0) (C 15 2))),
  (20, 313956, (BR (H 63 .id 0) (H 64 .id 0))),
  (20, 340628, (BR (H 65 .id 0) (C 15 2))),
  (20, 338324, (BR (H 65 .rev 0) (C 15 2))),
  (20, 207252, (BR (C 18 1) (H 66 .id 0))),
  (19, 412836, (BR (H 67 .id 0) (C 17 1))),
  (19, 85156, (BR (C 17 1) (H 68 .id 0))),
  (19, 414308, (BR (H 69 .id 0) (C 17 1))),
  (19, 340580, (BR (H 70 .id 0) (H 8 .flipRev 8))),
  (19, 313956, (BR (H 71 .id 0) (H 10 .flipRev 8))),
  (19, 340628, (BR (H 72 .id 0) (H 8 .flipRev 8))),
  (19, 338324, (BR (H 73 .id 0) (H 20 .id 0))),
  (19, 207252, (BR (H 74 .id 0) (H 6 .id 9))),
  (18, 150692, (BR (H 18 .id 0) (H 75 .id 0))),
  (18, 85156, (BR (H 76 .id 0) (C 13 2))),
  (18, 152164, (BR (H 7 .id 7) (H 77 .id 0))),
  (18, 78436, (BR (H 19 .id 0) (H 78 .id 0))),
  (18, 51812, (BR (C 16 1) (H 79 .id 0))),
  (18, 78484, (BR (H 16 .rev 2) (H 80 .id 0))),
  (18, 76180, (BR (H 76 .rev 0) (H 81 .id 0)))
]

private theorem certPairG5S10Slice1_ok :
    checkSlice [G5_mask, S10_mask] certPairG5S10Tbl 45 certPairG5S10Slice1 = true := rfl

private def certPairG5S10Slice2 : List (ℕ × ℕ × DT) := [
  (18, 207252, (BR (H 82 .id 0) (C 16 1))),
  (17, 19620, (BR (C 15 1) (H 83 .id 0))),
  (17, 85156, (BR (H 84 .id 0) (H 8 .flipRev 6))),
  (17, 21092, (BR (C 15 1) (H 85 .id 0))),
  (17, 78436, (BR (H 86 .id 0) (H 5 .id 7))),
  (17, 51812, (BR (H 87 .id 0) (H 6 .id 7))),
  (17, 78484, (BR (H 88 .id 0) (H 10 .flipRev 6))),
  (17, 38548, (BR (H 1 .rev 9) (H 17 .id 0))),
  (17, 76180, (BR (H 89 .id 0) (H 90 .id 0))),
  (16, 19620, (BR (H 91 .id 0) (H 92 .id 0))),
  (16, 21092, (BR (H 93 .id 0) (C 11 2))),
  (16, 12900, (BR (C 14 1) (H 94 .id 0))),
  (16, 19044, (BR (H 91 .rev 0) (H 16 .id 0))),
  (16, 51812, (BR (H 95 .id 0) (C 14 1))),
  (16, 12948, (BR (C 14 1) (H 96 .id 0))),
  (16, 38548, (BR (H 97 .id 0) (H 9 .id 5))),
  (16, 10644, (BR (C 14 1) (H 98 .id 0))),
  (15, 19620, (BR (H 99 .id 0) (H 10 .flipRev 4))),
  (15, 21092, (BR (H 100 .id 0) (H 1 .id 7))),
  (15, 12900, (BR (H 101 .id 0) (H 2 .id 7))),
  (15, 19044, (BR (H 102 .id 0) (H 103 .id 0))),
  (15, 12948, (BR (H 104 .id 0) (H 6 .id 5))),
  (15, 5780, (BR (C 13 1) (H 105 .id 0))),
  (15, 10644, (BR (H 106 .id 0) (C 10 2))),
  (14, 3236, (BR (C 12 1) (H 107 .id 0))),
  (14, 4708, (BR (H 0 .id 7) (H 108 .id 0))),
  (14, 12900, (BR (H 109 .id 0) (C 12 1))),
  (14, 2660, (BR (C 12 1) (H 110 .id 0))),
  (14, 12948, (BR (H 111 .id 0) (C 12 1))),
  (14, 5780, (BR (H 112 .id 0) (H 15 .id 0))),
  (14, 10644, (BR (H 113 .id 0) (H 8 .flipRev 3))),
  (14, 5300, (BR (H 112 .rev 0) (C 9 2))),
  (13, 3236, (BR (H 114 .id 0) (H 6 .id 3))),
  (13, 4708, (BR (H 115 .id 0) (H 116 .id 0))),
  (13, 2660, (BR (H 117 .id 0) (C 8 2))),
  (13, 4756, (BR (H 12 .id 0) (H 118 .id 0))),
  (13, 5780, (BR (H 119 .id 0) (H 1 .flipRev 5))),
  (13, 2452, (BR (H 117 .rev 0) (H 120 .id 0))),
  (13, 4916, (BR (H 13 .id 0) (H 4 .flip 4))),
  (13, 5300, (BR (H 121 .id 0) (H 14 .id 0))),
  (12, 3236, (BR (H 122 .id 0) (C 10 1))),
  (12, 612, (BR (C 10 1) (H 123 .id 0))),
  (12, 2660, (BR (H 124 .id 0) (H 8 .flipRev 1))),
  (12, 660, (BR (C 10 1) (H 125 .id 0))),
  (12, 1684, (BR (H 11 .id 0) (H 126 .id 0)))
]

private theorem certPairG5S10Slice2_ok :
    checkSlice [G5_mask, S10_mask] certPairG5S10Tbl 90 certPairG5S10Slice2 = true := rfl

private def certPairG5S10Slice3 : List (ℕ × ℕ × DT) := [
  (12, 2452, (BR (H 127 .id 0) (H 10 .flipRev 1))),
  (12, 820, (BR (C 10 1) (H 128 .id 0))),
  (12, 1204, (BR (H 1 .rev 4) (H 129 .id 0))),
  (11, 1188, (BR (H 7 .id 0) (H 130 .id 0))),
  (11, 612, (BR (H 131 .id 0) (H 132 .id 0))),
  (11, 660, (BR (H 133 .id 0) (C 6 2))),
  (11, 1684, (BR (H 134 .id 0) (C 9 1))),
  (11, 404, (BR (C 9 1) (H 135 .id 0))),
  (11, 820, (BR (H 136 .id 0) (H 8 .id 0))),
  (11, 1204, (BR (H 137 .id 0) (H 9 .id 0))),
  (11, 716, (BR (H 136 .rev 0) (H 10 .id 0))),
  (10, 164, (BR (C 8 1) (H 138 .id 0))),
  (10, 612, (BR (H 139 .id 0) (H 5 .id 0))),
  (10, 660, (BR (H 140 .id 0) (H 141 .id 0))),
  (10, 404, (BR (H 142 .id 0) (H 6 .id 0))),
  (10, 820, (BR (H 143 .id 0) (C 8 1))),
  (10, 180, (BR (C 8 1) (H 144 .id 0))),
  (10, 692, (BR (C 5 2) (H 141 .flipRev 0))),
  (10, 332, (BR (H 142 .rev 0) (C 5 2))),
  (10, 716, (BR (H 145 .id 0) (H 5 .flipRev 0))),
  (9, 164, (BR (H 146 .id 0) (C 4 2))),
  (9, 100, (BR (C 7 1) (H 147 .id 0))),
  (9, 148, (BR (H 146 .rev 0) (H 148 .id 0))),
  (9, 404, (BR (H 149 .id 0) (C 7 1))),
  (9, 308, (BR (H 3 .id 0) (H 150 .id 0))),
  (9, 180, (BR (H 151 .id 0) (H 152 .id 0))),
  (9, 332, (BR (H 153 .id 0) (H 150 .flipRev 0))),
  (9, 204, (BR (H 4 .id 0) (H 154 .id 0))),
  (8, 164, (BR (H 155 .id 0) (H 1 .id 0))),
  (8, 100, (BR (H 156 .id 0) (H 2 .id 0))),
  (8, 148, (BR (H 157 .id 0) (H 158 .id 0))),
  (8, 52, (BR (C 6 1) (H 159 .id 0))),
  (8, 180, (BR (H 160 .id 0) (H 1 .flipRev 0))),
  (8, 76, (BR (H 156 .rev 0) (H 161 .id 0))),
  (8, 204, (BR (H 162 .id 0) (C 6 1))),
  (8, 172, (BR (C 3 2) (H 158 .flipRev 0))),
  (7, 36, (BR (H 0 .id 0) (H 163 .id 0))),
  (7, 100, (BR (H 164 .id 0) (C 5 1))),
  (7, 20, (BR (C 5 1) (H 165 .id 0))),
  (7, 52, (BR (H 166 .id 0) (H 167 .id 0))),
  (7, 76, (BR (H 168 .id 0) (H 169 .id 0))),
  (7, 44, (BR (H 166 .rev 0) (H 170 .id 0))),
  (6, 36, (BR (H 171 .id 0) (H 172 .id 0))),
  (6, 20, (BR (H 173 .id 0) (C 1 2))),
  (6, 52, (BR (H 174 .id 0) (C 4 1)))
]

private theorem certPairG5S10Slice3_ok :
    checkSlice [G5_mask, S10_mask] certPairG5S10Tbl 135 certPairG5S10Slice3 = true := rfl

private def certPairG5S10Slice4 : List (ℕ × ℕ × DT) := [
  (6, 12, (BR (C 4 1) (H 175 .id 0))),
  (6, 44, (BR (H 176 .id 0) (H 172 .flipRev 0))),
  (5, 4, (BR (C 3 1) (H 177 .id 0))),
  (5, 20, (BR (H 178 .id 0) (H 179 .id 0))),
  (5, 12, (BR (H 180 .id 0) (H 181 .id 0))),
  (5, 10, (BR (H 178 .rev 0) (C 0 2))),
  (4, 4, (BR (H 182 .id 0) (H 183 .id 0))),
  (4, 12, (BR (H 184 .id 0) (C 2 1))),
  (4, 10, (BR (H 185 .id 0) (H 183 .flipRev 0))),
  (3, 4, (BR (H 186 .id 0) (H 187 .id 0))),
  (3, 2, (BR (H 186 .rev 0) (H 188 .id 0))),
  (2, 0, (BR (C 0 1) (H 189 .id 0))),
  (2, 2, (BR (H 190 .id 0) (H 189 .flipRev 0))),
  (1, 0, (BR (H 191 .id 0) (H 192 .id 0)))
]

private theorem certPairG5S10Slice4_ok :
    checkSlice [G5_mask, S10_mask] certPairG5S10Tbl 180 certPairG5S10Slice4 = true := rfl

theorem certPairG5S10_dead_false : DeadAny [G5_mask, S10_mask] [false] := by
  have hall : ∀ i < 194, ∀ len bits, certPairG5S10Tbl.get i = some (len, bits) →
      DeadAny [G5_mask, S10_mask] (decodeBits len bits) := by
    apply deadAny_of_idx_lt [G5_mask, S10_mask] certPairG5S10Tbl 194
    intro i hi
    by_cases h0 : i < 45
    · exact hstep_of_checkSlice certPairG5S10Slice0_ok i (by omega) h0
    by_cases h1 : i < 90
    · exact hstep_of_checkSlice certPairG5S10Slice1_ok i (by omega) h1
    by_cases h2 : i < 135
    · exact hstep_of_checkSlice certPairG5S10Slice2_ok i (by omega) h2
    by_cases h3 : i < 180
    · exact hstep_of_checkSlice certPairG5S10Slice3_ok i (by omega) h3
    · exact hstep_of_checkSlice certPairG5S10Slice4_ok i (by omega) hi
  have hget : certPairG5S10Tbl.get 193 = some (1, 0) := rfl
  exact hall 193 (by omega) 1 0 hget

theorem pair_G5_S10_unavoidable : ∀ W : ℕ → Bool, OccursDigraphInf (maskToDigraph G5_mask) W ∨ OccursDigraphInf (maskToDigraph S10_mask) W :=
  fun W => by rcases occursAnyInf_of_deadAny_false certPairG5S10_dead_false W with ⟨m, hm, ho⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl; exact Or.inl ho; exact Or.inr ho

end certPairG5S10Cert

end XYXAvoid
