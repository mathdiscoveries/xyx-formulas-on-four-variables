/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanNarBase

import Mathlib.Tactic

/-!
# O(1)-Heartbeat Structural Split Combinators for Narayana Certificates

Provides O(1)-stack-depth combinators (`checkNarTree_freeze_of`, `checkNarTree_freeze_split_of`,
`checkNarDesubTree_branchS_of`, `checkNarDesubTree_branchP_of`, `checkNarDesubTree_done_of`,
`checkNarBranch_tree_of`, `checkNarRoot_of`, `nar_state_of_get_root`) so any deep 4-variable
`NarTree` or `NarDesubTree` splits cleanly into shallow pure-kernel `rfl` sub-lemmas well under
default `maxRecDepth = 512` and `maxHeartbeats = 200000`.
-/

@[expose] public section

namespace XYXAvoid

section NarCertHelpers

theorem checkNarDesubTree_branchS_of {tbl : BinMap NState} {st : NState} {lmask : ℕ}
    {a : HalfAsg} {v : Fin 4} {c0 c1 : NarDesubTree}
    (hv : hasBit4 lmask v = true)
    (h0 : checkNarDesubTree tbl st lmask (a.setS v 0) c0 = true)
    (h1 : checkNarDesubTree tbl st lmask (a.setS v 1) c1 = true) :
    checkNarDesubTree tbl st lmask a (.branchS v c0 c1) = true := by
  unfold checkNarDesubTree
  rw [hv, h0, h1]
  rfl

theorem checkNarDesubTree_branchP_of {tbl : BinMap NState} {st : NState} {lmask : ℕ}
    {a : HalfAsg} {v : Fin 4} {c0 c1 : NarDesubTree}
    (hv : hasBit4 lmask v = true)
    (h0 : checkNarDesubTree tbl st lmask (a.setP v 0) c0 = true)
    (h1 : checkNarDesubTree tbl st lmask (a.setP v 1) c1 = true) :
    checkNarDesubTree tbl st lmask a (.branchP v c0 c1) = true := by
  unfold checkNarDesubTree
  rw [hv, h0, h1]
  rfl

theorem checkNarDesubTree_done_of {tbl : BinMap NState} {st st' : NState} {lmask : ℕ}
    {a : HalfAsg} {sw : SubWit}
    (hact : (((List.finRange 4).any fun v => hasBit4 (narActiveMask st) v) &&
      ((List.finRange 4).all fun v => !hasBit4 (narActiveMask st) v || hasBit4 lmask v)) = true)
    (hdes : desubNState a st = some st')
    (hsub : checkSubNar tbl st' sw = true) :
    checkNarDesubTree tbl st lmask a (.done sw) = true := by
  unfold checkNarDesubTree
  rw [hact, hdes]
  dsimp only
  rw [hsub]
  rfl

theorem checkNarBranch_tree_of {tbl : BinMap NState} {st st' : NState} {lmask : ℕ}
    {v : Fin 4} {val : List (Fin 3)} {t : NarTree}
    (hsub : substNState st v val = some st')
    (ht : checkNarTree tbl st' lmask t = true) :
    checkNarBranch tbl st lmask v val (.tree t) = true := by
  unfold checkNarBranch
  rw [hsub]
  exact ht

theorem checkNarBranch_sub_of {tbl : BinMap NState} {st st' : NState} {lmask : ℕ}
    {v : Fin 4} {val : List (Fin 3)} {sw : SubWit}
    (hsub : substNState st v val = some st')
    (hchk : checkSubNar tbl st' sw = true) :
    checkNarBranch tbl st lmask v val (.sub sw) = true := by
  unfold checkNarBranch
  rw [hsub]
  exact hchk

theorem checkNarTree_desub_of {tbl : BinMap NState} {st : NState} {lmask : ℕ}
    {dt : NarDesubTree}
    (hdt : checkNarDesubTree tbl st lmask {} dt = true) :
    checkNarTree tbl st lmask (.desub dt) = true := hdt

theorem checkNarTree_freeze_of {tbl : BinMap NState} {st : NState} {lmask : ℕ} {v : Fin 4}
    {longT : NarTree} {b0 b1 b2 b00 b01 b10 b12 b20 : NarBranch}
    (hv : (hasBit4 (narActiveMask st) v && !hasBit4 lmask v) = true)
    (hl : checkNarTree tbl st (setBit4 lmask v) longT = true)
    (h0 : checkNarBranch tbl st lmask v [0] b0 = true)
    (h1 : checkNarBranch tbl st lmask v [1] b1 = true)
    (h2 : checkNarBranch tbl st lmask v [2] b2 = true)
    (h00 : checkNarBranch tbl st lmask v [0, 0] b00 = true)
    (h01 : checkNarBranch tbl st lmask v [0, 1] b01 = true)
    (h10 : checkNarBranch tbl st lmask v [1, 0] b10 = true)
    (h12 : checkNarBranch tbl st lmask v [1, 2] b12 = true)
    (h20 : checkNarBranch tbl st lmask v [2, 0] b20 = true) :
    checkNarTree tbl st lmask (.freeze v longT b0 b1 b2 b00 b01 b10 b12 b20) = true := by
  unfold checkNarTree
  rw [hv, hl, h0, h1, h2, h00, h01, h10, h12, h20]
  rfl

theorem checkNarTree_freeze_fast_of {tbl : BinMap NState} {st : NState} {lmask : ℕ} {v : Fin 4}
    {longT : NarTree} {b0 b1 b2 b00 b01 b10 b12 b20 : NarBranch}
    (hv : (hasBit4 (narActiveMask st) v && !hasBit4 lmask v) = true)
    (hl : checkNarTree tbl st (setBit4 lmask v) longT = true)
    (hb : (checkNarBranch tbl st lmask v [0] b0 &&
      checkNarBranch tbl st lmask v [1] b1 &&
      checkNarBranch tbl st lmask v [2] b2 &&
      checkNarBranch tbl st lmask v [0, 0] b00 &&
      checkNarBranch tbl st lmask v [0, 1] b01 &&
      checkNarBranch tbl st lmask v [1, 0] b10 &&
      checkNarBranch tbl st lmask v [1, 2] b12 &&
      checkNarBranch tbl st lmask v [2, 0] b20) = true) :
    checkNarTree tbl st lmask (.freeze v longT b0 b1 b2 b00 b01 b10 b12 b20) = true := by
  unfold checkNarTree
  simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h00⟩, h01⟩, h10⟩, h12⟩, h20⟩
  rw [hv, hl, h0, h1, h2, h00, h01, h10, h12, h20]
  rfl

theorem checkNarRoot_of {tbl : BinMap NState} {st : NState} {tr : NarTree}
    (hwf : st.all NFrag.wf = true)
    (ht : checkNarTree tbl st 0 tr = true) :
    checkNarRoot tbl st tr = true := by
  unfold checkNarRoot
  rw [hwf, ht]
  rfl

theorem nar_state_of_get_root {tbl : BinMap NState} {i : ℕ} {st : NState} {tr : NarTree}
    (hget : tbl.get i = some st)
    (hroot : checkNarRoot tbl st tr = true) :
    ∃ st' tr', tbl.get i = some st' ∧ checkNarRoot tbl st' tr' = true :=
  ⟨st, tr, hget, hroot⟩

end NarCertHelpers

end XYXAvoid
