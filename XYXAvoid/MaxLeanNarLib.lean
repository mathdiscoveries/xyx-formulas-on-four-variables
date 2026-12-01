/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanNarP00
public import XYXAvoid.MaxLeanNarP01
public import XYXAvoid.MaxLeanNarP02
public import XYXAvoid.MaxLeanNarP03
public import XYXAvoid.MaxLeanNarP04
public import XYXAvoid.MaxLeanNarP05
public import XYXAvoid.MaxLeanNarP06
public import XYXAvoid.MaxLeanNarP07
public import XYXAvoid.MaxLeanNarP08
public import XYXAvoid.MaxLeanNarP09
public import XYXAvoid.MaxLeanNarP10
public import XYXAvoid.MaxLeanNarP11
public import XYXAvoid.MaxLeanNarP12
public import XYXAvoid.MaxLeanNarP13
public import XYXAvoid.MaxLeanNarP14
public import XYXAvoid.MaxLeanNarP15
public import XYXAvoid.MaxLeanNarP16
public import XYXAvoid.MaxLeanNarP17
public import XYXAvoid.MaxLeanNarP18
public import XYXAvoid.MaxLeanNarP19
public import XYXAvoid.MaxLeanNarP20
public import XYXAvoid.MaxLeanNarP21
public import XYXAvoid.MaxLeanNarP22
public import XYXAvoid.MaxLeanNarP23
public import XYXAvoid.MaxLeanNarP24
public import XYXAvoid.MaxLeanNarP25
public import XYXAvoid.MaxLeanNarP26
public import XYXAvoid.MaxLeanNarP27
public import XYXAvoid.MaxLeanNarP28
public import XYXAvoid.MaxLeanNarP29
public import XYXAvoid.MaxLeanNarP30
public import XYXAvoid.MaxLeanNarP31
public import XYXAvoid.MaxLeanNarP32
public import XYXAvoid.MaxLeanNarP33
public import XYXAvoid.MaxLeanNarP34
public import XYXAvoid.MaxLeanNarP35
public import XYXAvoid.MaxLeanNarP36
public import XYXAvoid.MaxLeanNarP37
public import XYXAvoid.MaxLeanNarP38
public import XYXAvoid.MaxLeanNarP39
public import XYXAvoid.MaxLeanNarP40
public import XYXAvoid.MaxLeanNarP41
public import XYXAvoid.MaxLeanNarP42
public import XYXAvoid.MaxLeanNarP43
public import XYXAvoid.MaxLeanNarP44
public import XYXAvoid.MaxLeanNarP45
public import XYXAvoid.MaxLeanNarP46
public import XYXAvoid.MaxLeanNarP47
public import XYXAvoid.MaxLeanNarP48
public import XYXAvoid.MaxLeanNarP49
public import XYXAvoid.MaxLeanNarP50
public import XYXAvoid.MaxLeanNarP51
public import XYXAvoid.MaxLeanNarP52
public import XYXAvoid.MaxLeanNarP53
public import XYXAvoid.MaxLeanNarP54
public import XYXAvoid.MaxLeanNarP55
public import XYXAvoid.MaxLeanNarP56

import Mathlib.Tactic

/-!
# Verified Shared Pure-Kernel Narayana Unsatisfiability Library (24026 states)
-/

@[expose] public section

namespace XYXAvoid

theorem nar_shared_step : ∀ i < 24026, ∃ st tr, certNarTbl.get i = some st ∧ checkNarRoot certNarTbl st tr = true := by
  intro i hi
  by_cases h0 : i < 13294
  · 
    by_cases h1 : i < 7000
    · 
      by_cases h2 : i < 3500
      · 
        by_cases h3 : i < 1500
        · 
          by_cases h4 : i < 500
          · exact nar_part0_ok i (by omega) (by omega)
          · 
            by_cases h5 : i < 1000
            · exact nar_part1_ok i (by omega) (by omega)
            · exact nar_part2_ok i (by omega) (by omega)
        · 
          by_cases h6 : i < 2500
          · 
            by_cases h7 : i < 2000
            · exact nar_part3_ok i (by omega) (by omega)
            · exact nar_part4_ok i (by omega) (by omega)
          · 
            by_cases h8 : i < 3000
            · exact nar_part5_ok i (by omega) (by omega)
            · exact nar_part6_ok i (by omega) (by omega)
      · 
        by_cases h9 : i < 5000
        · 
          by_cases h10 : i < 4000
          · exact nar_part7_ok i (by omega) (by omega)
          · 
            by_cases h11 : i < 4500
            · exact nar_part8_ok i (by omega) (by omega)
            · exact nar_part9_ok i (by omega) (by omega)
        · 
          by_cases h12 : i < 6000
          · 
            by_cases h13 : i < 5500
            · exact nar_part10_ok i (by omega) (by omega)
            · exact nar_part11_ok i (by omega) (by omega)
          · 
            by_cases h14 : i < 6500
            · exact nar_part12_ok i (by omega) (by omega)
            · exact nar_part13_ok i (by omega) (by omega)
    · 
      by_cases h15 : i < 10500
      · 
        by_cases h16 : i < 8500
        · 
          by_cases h17 : i < 7500
          · exact nar_part14_ok i (by omega) (by omega)
          · 
            by_cases h18 : i < 8000
            · exact nar_part15_ok i (by omega) (by omega)
            · exact nar_part16_ok i (by omega) (by omega)
        · 
          by_cases h19 : i < 9500
          · 
            by_cases h20 : i < 9000
            · exact nar_part17_ok i (by omega) (by omega)
            · exact nar_part18_ok i (by omega) (by omega)
          · 
            by_cases h21 : i < 10000
            · exact nar_part19_ok i (by omega) (by omega)
            · exact nar_part20_ok i (by omega) (by omega)
      · 
        by_cases h22 : i < 12000
        · 
          by_cases h23 : i < 11000
          · exact nar_part21_ok i (by omega) (by omega)
          · 
            by_cases h24 : i < 11500
            · exact nar_part22_ok i (by omega) (by omega)
            · exact nar_part23_ok i (by omega) (by omega)
        · 
          by_cases h25 : i < 12778
          · 
            by_cases h26 : i < 12500
            · exact nar_part24_ok i (by omega) (by omega)
            · exact nar_part25_ok i (by omega) (by omega)
          · 
            by_cases h27 : i < 13043
            · exact nar_part26_ok i (by omega) (by omega)
            · exact nar_part27_ok i (by omega) (by omega)
  · 
    by_cases h28 : i < 18322
    · 
      by_cases h29 : i < 15500
      · 
        by_cases h30 : i < 14249
        · 
          by_cases h31 : i < 13619
          · exact nar_part28_ok i (by omega) (by omega)
          · 
            by_cases h32 : i < 13952
            · exact nar_part29_ok i (by omega) (by omega)
            · exact nar_part30_ok i (by omega) (by omega)
        · 
          by_cases h33 : i < 14901
          · 
            by_cases h34 : i < 14672
            · exact nar_part31_ok i (by omega) (by omega)
            · exact nar_part32_ok i (by omega) (by omega)
          · 
            by_cases h35 : i < 15266
            · exact nar_part33_ok i (by omega) (by omega)
            · exact nar_part34_ok i (by omega) (by omega)
      · 
        by_cases h36 : i < 16565
        · 
          by_cases h37 : i < 15785
          · exact nar_part35_ok i (by omega) (by omega)
          · 
            by_cases h38 : i < 16107
            · exact nar_part36_ok i (by omega) (by omega)
            · exact nar_part37_ok i (by omega) (by omega)
        · 
          by_cases h39 : i < 17448
          · 
            by_cases h40 : i < 16948
            · exact nar_part38_ok i (by omega) (by omega)
            · exact nar_part39_ok i (by omega) (by omega)
          · 
            by_cases h41 : i < 17948
            · exact nar_part40_ok i (by omega) (by omega)
            · exact nar_part41_ok i (by omega) (by omega)
    · 
      by_cases h42 : i < 20743
      · 
        by_cases h43 : i < 19631
        · 
          by_cases h44 : i < 18742
          · exact nar_part42_ok i (by omega) (by omega)
          · 
            by_cases h45 : i < 19238
            · exact nar_part43_ok i (by omega) (by omega)
            · exact nar_part44_ok i (by omega) (by omega)
        · 
          by_cases h46 : i < 20097
          · 
            by_cases h47 : i < 19836
            · exact nar_part45_ok i (by omega) (by omega)
            · exact nar_part46_ok i (by omega) (by omega)
          · 
            by_cases h48 : i < 20412
            · exact nar_part47_ok i (by omega) (by omega)
            · exact nar_part48_ok i (by omega) (by omega)
      · 
        by_cases h49 : i < 22262
        · 
          by_cases h50 : i < 21608
          · 
            by_cases h51 : i < 21145
            · exact nar_part49_ok i (by omega) (by omega)
            · exact nar_part50_ok i (by omega) (by omega)
          · 
            by_cases h52 : i < 21989
            · exact nar_part51_ok i (by omega) (by omega)
            · exact nar_part52_ok i (by omega) (by omega)
        · 
          by_cases h53 : i < 23092
          · 
            by_cases h54 : i < 22595
            · exact nar_part53_ok i (by omega) (by omega)
            · exact nar_part54_ok i (by omega) (by omega)
          · 
            by_cases h55 : i < 23592
            · exact nar_part55_ok i (by omega) (by omega)
            · exact nar_part56_ok i (by omega) (by omega)

theorem nar_shared_tbl_unsat : ∀ idx st, certNarTbl.get idx = some st → ∀ μ : ℕ, ¬ SatNState st μ :=
  nar_table_unsat_of_cert certNarTbl 24026 nar_shared_step (binMap_keys_lt_of_check certNarTbl_keys_ok)

end XYXAvoid
