/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanNarTbl0
public import XYXAvoid.MaxLeanNarTbl1
public import XYXAvoid.MaxLeanNarTbl2
public import XYXAvoid.MaxLeanNarTbl3
public import XYXAvoid.MaxLeanNarTbl4
public import XYXAvoid.MaxLeanNarTbl5
public import XYXAvoid.MaxLeanNarTbl6
public import XYXAvoid.MaxLeanNarTbl7
public import XYXAvoid.MaxLeanNarTbl8
public import XYXAvoid.MaxLeanNarTbl9
public import XYXAvoid.MaxLeanNarTbl10
public import XYXAvoid.MaxLeanNarTbl11
public import XYXAvoid.MaxLeanNarTbl12
public import XYXAvoid.MaxLeanNarTbl13
public import XYXAvoid.MaxLeanNarTbl14
public import XYXAvoid.MaxLeanNarTbl15

import Mathlib.Tactic

/-!
# Shared Pure-Kernel Narayana State Table (24026 states across 16 shards)
-/

@[expose] public section

namespace XYXAvoid

section NarTblMaster

local notation "E" => (BinMap.empty : BinMap NState)
local notation "N" => @BinMap.node NState
local notation "NF" => NFrag.mk

def certNarTbl : BinMap NState :=
  (N (some [(NF [0] [] [] [] 1 1),(NF [0] [] [] [1] 2 1)]) (N (some [(NF [0] [] [] [] 1 2),(NF [0] [] [] [] 7 4)]) (N (some [(NF [0] [] [] [] 1 4),(NF [0] [] [0,1,2] [] 5 4)]) (N (some [(NF [0] [] [] [] 2 2),(NF [0,0] [[0]] [] [] 7 7)]) certNarTblShard0 certNarTblShard1) (N none certNarTblShard2 certNarTblShard3)) (N none (N (some [(NF [0] [] [] [] 2 1),(NF [0,0] [[1,0]] [] [] 7 7)]) certNarTblShard4 certNarTblShard5) (N none certNarTblShard6 certNarTblShard7))) (N none (N (some [(NF [0] [] [] [] 1 2),(NF [0] [] [0,1,2] [1] 5 4)]) (N (some [(NF [0] [] [] [] 2 2),(NF [0] [] [] [] 7 4)]) certNarTblShard8 certNarTblShard9) (N none certNarTblShard10 certNarTblShard11)) (N none (N (some [(NF [0] [] [] [] 2 1),(NF [0,0] [[0,0]] [] [] 7 7)]) certNarTblShard12 certNarTblShard13) (N none certNarTblShard14 certNarTblShard15))))

theorem certNarTbl_keys_ok : checkBinMapKeysLt 24026 certNarTbl = true := by
  simp only [checkBinMapKeysLt, checkBinMapKeysLt.go, certNarTbl]
  rfl

end NarTblMaster

end XYXAvoid
