/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanSigmaS10P0
public import XYXAvoid.MaxLeanSigmaS10P1
public import XYXAvoid.MaxLeanSigmaS10P2
public import XYXAvoid.MaxLeanSigmaS10P3
public import XYXAvoid.MaxLeanSigmaS10P4
public import XYXAvoid.MaxLeanSigmaS10P5
public import XYXAvoid.MaxLeanSigmaS10P6
public import XYXAvoid.MaxLeanSigmaS10P7
public import XYXAvoid.MaxLeanSigmaS10P8
public import XYXAvoid.MaxLeanSigmaS10P9
public import XYXAvoid.MaxLeanSigmaS10P10
public import XYXAvoid.MaxLeanSigmaS10P11
public import XYXAvoid.MaxLeanSigmaS10P12
public import XYXAvoid.MaxLeanSigmaS10P13
public import XYXAvoid.MaxLeanSigmaS10P14
public import XYXAvoid.MaxLeanSigmaS10P15
public import XYXAvoid.MaxLeanSigmaS10P16
public import XYXAvoid.MaxLeanSigmaS10P17
public import XYXAvoid.MaxLeanSigmaS10P18
public import XYXAvoid.MaxLeanSigmaS10P19
public import XYXAvoid.MaxLeanSigmaS10P20
public import XYXAvoid.MaxLeanSigmaS10P21
public import XYXAvoid.MaxLeanSigmaS10P22
public import XYXAvoid.MaxLeanSigmaS10P23
public import XYXAvoid.MaxLeanSigmaS10P24
public import XYXAvoid.MaxLeanSigmaS10P25
public import XYXAvoid.MaxLeanSigmaS10P26
public import XYXAvoid.MaxLeanSigmaS10P27
public import XYXAvoid.MaxLeanSigmaS10P28
public import XYXAvoid.MaxLeanSigmaS10P29
public import XYXAvoid.MaxLeanSigmaS10P30
public import XYXAvoid.MaxLeanSigmaS10P31
public import XYXAvoid.MaxLeanSigmaS10P32
public import XYXAvoid.MaxLeanSigmaS10P33
public import XYXAvoid.MaxLeanSigmaS10P34
public import XYXAvoid.MaxLeanSigmaS10P35
public import XYXAvoid.MaxLeanSigmaS10P36
public import XYXAvoid.MaxLeanSigmaS10P37
public import XYXAvoid.MaxLeanSigmaS10P38
public import XYXAvoid.MaxLeanSigmaS10P39
public import XYXAvoid.MaxLeanSigmaS10P40

import Mathlib.Tactic

/-!
# Pure-Kernel Proof of `AvoidsDigraphInf S10 W_sigma` (3907 states)
-/

@[expose] public section

namespace XYXAvoid

theorem W_sigma_avoids_S10 : AvoidsDigraphInf (maskToDigraph S10_mask) W_sigma := by
  apply avoids_W_sigma_of_cert S10_mask certSigmaS10Tbl 3907
  · intro i hi
    by_cases h0 : i < 1847
    · 
      by_cases h1 : i < 679
      · 
        by_cases h2 : i < 401
        · 
          by_cases h3 : i < 176
          · 
            by_cases h4 : i < 96
            · exact sigmaS10P0_ok i (by omega) (by omega)
            · exact sigmaS10P1_ok i (by omega) (by omega)
          · 
            by_cases h5 : i < 177
            · exact sigmaS10P2_ok i (by omega) (by omega)
            · 
              by_cases h6 : i < 295
              · exact sigmaS10P3_ok i (by omega) (by omega)
              · exact sigmaS10P4_ok i (by omega) (by omega)
        · 
          by_cases h7 : i < 503
          · 
            by_cases h8 : i < 480
            · exact sigmaS10P5_ok i (by omega) (by omega)
            · exact sigmaS10P6_ok i (by omega) (by omega)
          · 
            by_cases h9 : i < 504
            · exact sigmaS10P7_ok i (by omega) (by omega)
            · 
              by_cases h10 : i < 595
              · exact sigmaS10P8_ok i (by omega) (by omega)
              · exact sigmaS10P9_ok i (by omega) (by omega)
      · 
        by_cases h11 : i < 1394
        · 
          by_cases h12 : i < 1008
          · 
            by_cases h13 : i < 820
            · exact sigmaS10P10_ok i (by omega) (by omega)
            · exact sigmaS10P11_ok i (by omega) (by omega)
          · 
            by_cases h14 : i < 1166
            · exact sigmaS10P12_ok i (by omega) (by omega)
            · 
              by_cases h15 : i < 1293
              · exact sigmaS10P13_ok i (by omega) (by omega)
              · exact sigmaS10P14_ok i (by omega) (by omega)
        · 
          by_cases h16 : i < 1549
          · 
            by_cases h17 : i < 1485
            · exact sigmaS10P15_ok i (by omega) (by omega)
            · exact sigmaS10P16_ok i (by omega) (by omega)
          · 
            by_cases h18 : i < 1663
            · exact sigmaS10P17_ok i (by omega) (by omega)
            · 
              by_cases h19 : i < 1760
              · exact sigmaS10P18_ok i (by omega) (by omega)
              · exact sigmaS10P19_ok i (by omega) (by omega)
    · 
      by_cases h20 : i < 2663
      · 
        by_cases h21 : i < 2359
        · 
          by_cases h22 : i < 2045
          · 
            by_cases h23 : i < 1932
            · exact sigmaS10P20_ok i (by omega) (by omega)
            · exact sigmaS10P21_ok i (by omega) (by omega)
          · 
            by_cases h24 : i < 2168
            · exact sigmaS10P22_ok i (by omega) (by omega)
            · 
              by_cases h25 : i < 2260
              · exact sigmaS10P23_ok i (by omega) (by omega)
              · exact sigmaS10P24_ok i (by omega) (by omega)
        · 
          by_cases h26 : i < 2488
          · 
            by_cases h27 : i < 2429
            · exact sigmaS10P25_ok i (by omega) (by omega)
            · exact sigmaS10P26_ok i (by omega) (by omega)
          · 
            by_cases h28 : i < 2527
            · exact sigmaS10P27_ok i (by omega) (by omega)
            · 
              by_cases h29 : i < 2593
              · exact sigmaS10P28_ok i (by omega) (by omega)
              · exact sigmaS10P29_ok i (by omega) (by omega)
      · 
        by_cases h30 : i < 3123
        · 
          by_cases h31 : i < 2770
          · 
            by_cases h32 : i < 2727
            · exact sigmaS10P30_ok i (by omega) (by omega)
            · exact sigmaS10P31_ok i (by omega) (by omega)
          · 
            by_cases h33 : i < 2870
            · exact sigmaS10P32_ok i (by omega) (by omega)
            · 
              by_cases h34 : i < 3005
              · exact sigmaS10P33_ok i (by omega) (by omega)
              · exact sigmaS10P34_ok i (by omega) (by omega)
        · 
          by_cases h35 : i < 3466
          · 
            by_cases h36 : i < 3228
            · exact sigmaS10P35_ok i (by omega) (by omega)
            · 
              by_cases h37 : i < 3326
              · exact sigmaS10P36_ok i (by omega) (by omega)
              · exact sigmaS10P37_ok i (by omega) (by omega)
          · 
            by_cases h38 : i < 3574
            · exact sigmaS10P38_ok i (by omega) (by omega)
            · 
              by_cases h39 : i < 3771
              · exact sigmaS10P39_ok i (by omega) (by omega)
              · exact sigmaS10P40_ok i (by omega) (by omega)
  · exact binMap_keys_lt_of_check certSigmaS10Tbl_keys_lt
  · exact certSigmaS10Tbl_get0
  · refine ⟨rfl, ?_⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨0, 2, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨0, 3, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨1, 0, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨1, 2, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨1, 3, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨2, 0, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨2, 3, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨3, 1, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨3, 2, ⟨by decide, rfl⟩, rfl⟩

end XYXAvoid
