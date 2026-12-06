/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
import XYXAvoid.FourVariables

/-!
# Palomar Challenge Bridge for `XYXAvoid`

Proves the 8 self-contained, proof-free specification theorems in
`XYXAvoid.Challenge` directly from `XYXAvoid.FourVariables` so that Palomar
Comparator sees byte-identical kernel expressions.
-/

@[expose] public section

namespace XYXAvoid.Challenge

/-- Length-`n` prefix of an infinite word `W : ℕ → α`. -/
def prefixOf {α : Type*} (W : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => W i.val

/-- Contiguous factor occurrence of `u` inside an infinite word `W : ℕ → α`. -/
def IsFactorInf {α : Type*} (u : List α) (W : ℕ → α) : Prop :=
  ∃ i : ℕ, ∀ j (hj : j < u.length), W (i + j) = u[j]

/-- A loopless directed graph on vertex type `V`. -/
structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

/-- A vertex-bijective subgraph embedding `H ↪ G`. -/
structure DigraphEmb {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) where
  toEquiv : V₁ ≃ V₂
  map_adj : ∀ {u v : V₁}, H.adj u v → G.adj (toEquiv u) (toEquiv v)

/-- Occurrence of the XYX-formula of `G` in an infinite word `W : ℕ → α`. -/
def OccursDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W

/-- An infinite word `W` avoids the XYX-formula of `G`. -/
def AvoidsDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ¬ OccursDigraphInf G W

/-- The XYX-formula of `G` is 2-avoidable iff some infinite binary word avoids it. -/
def Avoidable2 {V : Type*} (G : LooplessDigraph V) : Prop :=
  ∃ W : ℕ → Bool, AvoidsDigraphInf G W

/-- Total word-length measure of an assignment `h : V → List α`. -/
def occMeasure {V α : Type*} [Fintype V] (h : V → List α) : ℕ :=
  ∑ v : V, (h v).length

/-- 12-bit mask representing a loopless digraph on `Fin 4`. -/
abbrev Mask4 := Fin 4096

/-- Powers of 2 for the 12 arc positions. -/
def pow2 (i : Fin 12) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | _ => 2048

/-- Bit `i` of a natural number `m`. -/
def hasBit (m : ℕ) (i : Fin 12) : Bool :=
  (m / pow2 i) % 2 == 1

/-- Pack 12 booleans into a 12-bit natural number. -/
def packBits (b : Fin 12 → Bool) : ℕ :=
  (if b 0 then 1 else 0) +
  (if b 1 then 2 else 0) +
  (if b 2 then 4 else 0) +
  (if b 3 then 8 else 0) +
  (if b 4 then 16 else 0) +
  (if b 5 then 32 else 0) +
  (if b 6 then 64 else 0) +
  (if b 7 then 128 else 0) +
  (if b 8 then 256 else 0) +
  (if b 9 then 512 else 0) +
  (if b 10 then 1024 else 0) +
  (if b 11 then 2048 else 0)

/-- Enumeration of the 12 ordered pairs `(u, v)` of distinct vertices in `Fin 4`. -/
def arcOfIdx (i : Fin 12) : Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 0)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (2, 0)
  | 7 => (2, 1)
  | 8 => (2, 3)
  | 9 => (3, 0)
  | 10 => (3, 1)
  | _ => (3, 2)

/-- Arc index `Fin 12` for an ordered pair `(u, v)` of distinct vertices in `Fin 4`. -/
def idxOfArc (u v : Fin 4) : Fin 12 :=
  match u.val, v.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 0 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 2, 0 => 6
  | 2, 1 => 7
  | 2, 3 => 8
  | 3, 0 => 9
  | 3, 1 => 10
  | 3, 2 => 11
  | _, _ => 0

/-- Convert a 12-bit mask `m : Mask4` into a `LooplessDigraph (Fin 4)`. -/
def maskToDigraph (m : Mask4) : LooplessDigraph (Fin 4) where
  adj u v := u ≠ v ∧ hasBit m.val (idxOfArc u v) = true
  loopless _ h := h.1 rfl

/-- Number of arcs (popcount) of a 12-bit mask. -/
def arcCount (m : ℕ) : ℕ :=
  (List.finRange 12).countP (fun i => hasBit m i)

/-- Helper to build a function `Fin 4 → Fin 4`. -/
def mkPerm4 (a b c d : Fin 4) (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Explicit enumeration of all 24 permutations of `Fin 4` in lexicographic order. -/
def perm4Fun (k : Fin 24) : Fin 4 → Fin 4 :=
  match k.val with
  | 0  => mkPerm4 0 1 2 3
  | 1  => mkPerm4 0 1 3 2
  | 2  => mkPerm4 0 2 1 3
  | 3  => mkPerm4 0 2 3 1
  | 4  => mkPerm4 0 3 1 2
  | 5  => mkPerm4 0 3 2 1
  | 6  => mkPerm4 1 0 2 3
  | 7  => mkPerm4 1 0 3 2
  | 8  => mkPerm4 1 2 0 3
  | 9  => mkPerm4 1 2 3 0
  | 10 => mkPerm4 1 3 0 2
  | 11 => mkPerm4 1 3 2 0
  | 12 => mkPerm4 2 0 1 3
  | 13 => mkPerm4 2 0 3 1
  | 14 => mkPerm4 2 1 0 3
  | 15 => mkPerm4 2 1 3 0
  | 16 => mkPerm4 2 3 0 1
  | 17 => mkPerm4 2 3 1 0
  | 18 => mkPerm4 3 0 1 2
  | 19 => mkPerm4 3 0 2 1
  | 20 => mkPerm4 3 1 0 2
  | 21 => mkPerm4 3 1 2 0
  | 22 => mkPerm4 3 2 0 1
  | _  => mkPerm4 3 2 1 0

/-- Inverse index of each of the 24 permutations in `S_4`. -/
def perm4InvIdx (k : Fin 24) : Fin 24 :=
  match k.val with
  | 0  => 0
  | 1  => 1
  | 2  => 2
  | 3  => 4
  | 4  => 3
  | 5  => 5
  | 6  => 6
  | 7  => 7
  | 8  => 12
  | 9  => 18
  | 10 => 13
  | 11 => 19
  | 12 => 8
  | 13 => 10
  | 14 => 14
  | 15 => 20
  | 16 => 16
  | 17 => 22
  | 18 => 9
  | 19 => 11
  | 20 => 15
  | 21 => 21
  | 22 => 17
  | _  => 23

/-- Action of permutation `k` on arc index `i`. -/
def permArc (k : Fin 24) (i : Fin 12) : Fin 12 :=
  let p := arcOfIdx i
  idxOfArc (perm4Fun k p.1) (perm4Fun k p.2)

/-- Inverse action of permutation `k` on arc index `j`. -/
def permArcInv (k : Fin 24) (j : Fin 12) : Fin 12 :=
  permArc (perm4InvIdx k) j

/-- Action of permutation `k ∈ S_4` on a 12-bit digraph mask (as a `Nat`). -/
def permMaskNat (k : Fin 24) (m : ℕ) : ℕ :=
  packBits (fun j => hasBit m (permArcInv k j))

/-- Canonical `S_4`-orbit representative value of `m : Mask4`. -/
def canon4Val (m : Mask4) : ℕ :=
  (List.finRange 24).foldl (fun acc k => Nat.min acc (permMaskNat k m.val)) m.val

/-- Canonical `S_4`-orbit representative `canon4 : Mask4 → Mask4`. -/
def canon4 (m : Mask4) : Mask4 :=
  Fin.ofNat 4096 (canon4Val m)

/-- All isomorphism classes of loopless digraphs on `Fin 4` (including the empty digraph). -/
def allClasses4 : Finset Mask4 :=
  Finset.image canon4 Finset.univ

/-- All non-empty isomorphism classes of loopless digraphs on `Fin 4`. -/
def nonemptyClasses4 : Finset Mask4 :=
  allClasses4.filter (fun m => m.val ≠ 0)

def S1_mask  : Mask4 := 511
def G2_mask  : Mask4 := 2303
def G3_mask  : Mask4 := 895
def G4_mask  : Mask4 := 3295
def G5_mask  : Mask4 := 1887
def G6_mask  : Mask4 := 3511
def S10_mask : Mask4 := 3455

def M1_mask  : Mask4 := 1791
def M2_mask  : Mask4 := 1407
def M3_mask  : Mask4 := 2431
def M4_mask  : Mask4 := 3423
def M5_mask  : Mask4 := 3487

/-- The 7 minimal 2-avoidable 4-vertex loopless digraph masks: `S1, G2, G3, G4, G5, G6, S10`. -/
def min7Masks (i : Fin 7) : Mask4 :=
  match i.val with
  | 0 => S1_mask
  | 1 => G2_mask
  | 2 => G3_mask
  | 3 => G4_mask
  | 4 => G5_mask
  | 5 => G6_mask
  | _ => S10_mask

/-- The 5 maximal unavoidable 4-vertex loopless digraph masks: `M1..M5`. -/
def max5Masks (j : Fin 5) : Mask4 :=
  match j.val with
  | 0 => M1_mask
  | 1 => M2_mask
  | 2 => M3_mask
  | 3 => M4_mask
  | _ => M5_mask

def S1_graph  : LooplessDigraph (Fin 4) := maskToDigraph S1_mask
def G2_graph  : LooplessDigraph (Fin 4) := maskToDigraph G2_mask
def G3_graph  : LooplessDigraph (Fin 4) := maskToDigraph G3_mask
def G4_graph  : LooplessDigraph (Fin 4) := maskToDigraph G4_mask
def G5_graph  : LooplessDigraph (Fin 4) := maskToDigraph G5_mask
def G6_graph  : LooplessDigraph (Fin 4) := maskToDigraph G6_mask
def S10_graph : LooplessDigraph (Fin 4) := maskToDigraph S10_mask

def min7Graph (i : Fin 7) : LooplessDigraph (Fin 4) := maskToDigraph (min7Masks i)
def max5Graph (j : Fin 5) : LooplessDigraph (Fin 4) := maskToDigraph (max5Masks j)

/-- Upward-closure predicate: at least one of the 7 minimal digraphs embeds into `c`. -/
def isAboveMin7 (c : Mask4) : Prop :=
  ∃ i : Fin 7, Nonempty (DigraphEmb (min7Graph i) (maskToDigraph c))

/-- Downward-closure predicate: `c` embeds into at least one of the 5 maximal digraphs. -/
def isBelowMax5 (c : Mask4) : Prop :=
  ∃ j : Fin 5, Nonempty (DigraphEmb (maskToDigraph c) (max5Graph j))

open Classical in
/-- The `Finset` of avoidable non-empty isomorphism classes. -/
noncomputable def avoidableClasses4 : Finset Mask4 :=
  nonemptyClasses4.filter isAboveMin7

open Classical in
/-- The `Finset` of unavoidable non-empty isomorphism classes. -/
noncomputable def unavoidableClasses4 : Finset Mask4 :=
  nonemptyClasses4.filter (fun c => ¬ isAboveMin7 c)

/-- Apply a morphism letter-by-letter to a finite word. -/
def applyMorph {α β : Type*} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

/-- Iterate an endomorphism `f` `n` times on a finite word. -/
def iterMorph {α : Type*} (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

/-- Narayana morphism `fNar : Fin 3 → List (Fin 3)` (`0 ↦ 01, 1 ↦ 2, 2 ↦ 0`). -/
def fNar : Fin 3 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [2]
  | 2 => [0]

/-- The infinite Narayana word `nar = fNar^ω(0)`. -/
def nar (i : ℕ) : Fin 3 := (iterMorph fNar i [0]).getD i 0

/-- Binary morphism `α : Fin 3 → List Bool` (`0 ↦ 0, 1 ↦ 11, 2 ↦ 01`). -/
def alpha : Fin 3 → List Bool
  | 0 => [false]
  | 1 => [true, true]
  | 2 => [false, true]

/-- Binary morphism `β : Fin 3 → List Bool` (`0 ↦ 01, 1 ↦ 0, 2 ↦ 0110`). -/
def beta : Fin 3 → List Bool
  | 0 => [false, true]
  | 1 => [false]
  | 2 => [false, true, true, false]

/-- Binary morphism `γ : Fin 3 → List Bool` (`0 ↦ 001, 1 ↦ 1001, 2 ↦ 101`). -/
def gamma : Fin 3 → List Bool
  | 0 => [false, false, true]
  | 1 => [true, false, false, true]
  | 2 => [true, false, true]

/-- `W_alpha = α(nar)`. -/
def W_alpha (i : ℕ) : Bool := (applyMorph alpha (prefixOf nar (i + 1))).getD i false

/-- `W_beta = β(nar)`. -/
def W_beta (i : ℕ) : Bool := (applyMorph beta (prefixOf nar (i + 1))).getD i false

/-- `W_gamma = γ(nar)`. -/
def W_gamma (i : ℕ) : Bool := (applyMorph gamma (prefixOf nar (i + 1))).getD i false

/-- The binary bifix morphism `σ : Bool → List Bool`: `0 ↦ 001011`, `1 ↦ 0011001`. -/
def fSigma : Bool → List Bool
  | false => [false, false, true, false, true, true]
  | true => [false, false, true, true, false, false, true]

/-- The infinite binary fixed point `W_sigma = fSigma^ω(0)`. -/
def W_sigma (i : ℕ) : Bool := (iterMorph fSigma i [false]).getD i false

/-- Two minimal classes `i, j : Fin 7` are jointly 2-avoidable when a single infinite binary
word avoids both. -/
def min7PairCompatible (i j : Fin 7) : Prop :=
  ∃ W : ℕ → Bool, AvoidsDigraphInf (min7Graph i) W ∧ AvoidsDigraphInf (min7Graph j) W

/-! ### Private bridge lemmas to `XYXAvoid` -/

private def toLibG {V : Type*} (G : LooplessDigraph V) : XYXAvoid.LooplessDigraph V :=
  ⟨G.adj, G.loopless⟩

private theorem emb_iff_lib {V₁ V₂ : Type*} (H : LooplessDigraph V₁) (G : LooplessDigraph V₂) :
    Nonempty (DigraphEmb H G) ↔ Nonempty (XYXAvoid.DigraphEmb (toLibG H) (toLibG G)) :=
  ⟨fun ⟨e⟩ => ⟨⟨e.toEquiv, e.map_adj⟩⟩, fun ⟨e⟩ => ⟨⟨e.toEquiv, e.map_adj⟩⟩⟩

private theorem list_getD_eq {α : Type*} :
    ∀ (l : List α) (n : ℕ) (d : α) (h : n < l.length), l.getD n d = l[n]'h
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, n + 1, d, h => list_getD_eq t n d (Nat.lt_of_succ_lt_succ h)

private theorem iterMorph_eq {α : Type*} (f : α → List α) :
    ∀ (n : ℕ) (w : List α), iterMorph f n w = XYXAvoid.iterMorph f n w
  | 0, _ => rfl
  | n + 1, w => congrArg (XYXAvoid.applyMorph f) (iterMorph_eq f n w)

private theorem fNar_eq : fNar = XYXAvoid.fNar := by
  funext x
  fin_cases x <;> rfl

private theorem alpha_eq : alpha = XYXAvoid.alpha := by
  funext x
  fin_cases x <;> rfl

private theorem beta_eq : beta = XYXAvoid.beta := by
  funext x
  fin_cases x <;> rfl

private theorem gamma_eq : gamma = XYXAvoid.gamma := by
  funext x
  fin_cases x <;> rfl

private theorem fSigma_eq : fSigma = XYXAvoid.fSigma := by
  funext x
  cases x <;> rfl

private theorem nar_eq : nar = XYXAvoid.nar := by
  funext i
  change (iterMorph fNar i [0]).getD i 0 =
    (XYXAvoid.iterMorph XYXAvoid.fNar i [0])[i]'(
      XYXAvoid.lt_iterMorph_length XYXAvoid.fNar 0 XYXAvoid.fNar_nonempty XYXAvoid.fNar_prolongable i)
  rw [fNar_eq, iterMorph_eq]
  exact list_getD_eq _ i 0
    (XYXAvoid.lt_iterMorph_length XYXAvoid.fNar 0 XYXAvoid.fNar_nonempty XYXAvoid.fNar_prolongable i)

private theorem W_alpha_eq : W_alpha = XYXAvoid.W_alpha := by
  funext i
  change (applyMorph alpha (prefixOf nar (i + 1))).getD i false =
    (XYXAvoid.applyMorph XYXAvoid.alpha (XYXAvoid.prefixOf XYXAvoid.nar (i + 1)))[i]'(
      XYXAvoid.lt_applyMorph_prefix_length XYXAvoid.alpha XYXAvoid.alpha_nonempty XYXAvoid.nar i)
  rw [alpha_eq, nar_eq]
  exact list_getD_eq _ i false
    (XYXAvoid.lt_applyMorph_prefix_length XYXAvoid.alpha XYXAvoid.alpha_nonempty XYXAvoid.nar i)

private theorem W_beta_eq : W_beta = XYXAvoid.W_beta := by
  funext i
  change (applyMorph beta (prefixOf nar (i + 1))).getD i false =
    (XYXAvoid.applyMorph XYXAvoid.beta (XYXAvoid.prefixOf XYXAvoid.nar (i + 1)))[i]'(
      XYXAvoid.lt_applyMorph_prefix_length XYXAvoid.beta XYXAvoid.beta_nonempty XYXAvoid.nar i)
  rw [beta_eq, nar_eq]
  exact list_getD_eq _ i false
    (XYXAvoid.lt_applyMorph_prefix_length XYXAvoid.beta XYXAvoid.beta_nonempty XYXAvoid.nar i)

private theorem W_gamma_eq : W_gamma = XYXAvoid.W_gamma := by
  funext i
  change (applyMorph gamma (prefixOf nar (i + 1))).getD i false =
    (XYXAvoid.applyMorph XYXAvoid.gamma (XYXAvoid.prefixOf XYXAvoid.nar (i + 1)))[i]'(
      XYXAvoid.lt_applyMorph_prefix_length XYXAvoid.gamma XYXAvoid.gamma_nonempty XYXAvoid.nar i)
  rw [gamma_eq, nar_eq]
  exact list_getD_eq _ i false
    (XYXAvoid.lt_applyMorph_prefix_length XYXAvoid.gamma XYXAvoid.gamma_nonempty XYXAvoid.nar i)

private theorem W_sigma_eq : W_sigma = XYXAvoid.W_sigma := by
  funext i
  change (iterMorph fSigma i [false]).getD i false =
    (XYXAvoid.iterMorph XYXAvoid.fSigma i [false])[i]'(
      XYXAvoid.lt_iterMorph_length XYXAvoid.fSigma false XYXAvoid.fSigma_nonempty XYXAvoid.fSigma_prolongable i)
  rw [fSigma_eq, iterMorph_eq]
  exact list_getD_eq _ i false
    (XYXAvoid.lt_iterMorph_length XYXAvoid.fSigma false XYXAvoid.fSigma_nonempty XYXAvoid.fSigma_prolongable i)

private theorem canon4_eq (m : Mask4) : canon4 m = XYXAvoid.canon4 m := by
  apply Fin.ext
  change canon4Val m % 4096 = XYXAvoid.canon4Val m
  exact Nat.mod_eq_of_lt (XYXAvoid.canon4Val_lt m)

private theorem allClasses4_eq : allClasses4 = XYXAvoid.allClasses4 := by
  unfold allClasses4 XYXAvoid.allClasses4
  have hfn : canon4 = XYXAvoid.canon4 := funext canon4_eq
  rw [hfn]

private theorem nonemptyClasses4_eq : nonemptyClasses4 = XYXAvoid.nonemptyClasses4 := by
  unfold nonemptyClasses4 XYXAvoid.nonemptyClasses4
  rw [allClasses4_eq]

private theorem min7Masks_eq (i : Fin 7) : min7Masks i = XYXAvoid.min7Masks i := by
  fin_cases i <;> rfl

private theorem max5Masks_eq (j : Fin 5) : max5Masks j = XYXAvoid.max5Masks j := by
  fin_cases j <;> rfl

private theorem isAboveMin7_iff (c : Mask4) : isAboveMin7 c ↔ XYXAvoid.isAboveMin7 c := by
  constructor
  · rintro ⟨i, he⟩
    refine ⟨i, (XYXAvoid.embedsMask_iff_nonempty_emb (XYXAvoid.min7Masks i) c).mpr ?_⟩
    rw [← min7Masks_eq i]
    exact (emb_iff_lib (min7Graph i) (maskToDigraph c)).mp he
  · rintro ⟨i, he⟩
    have hne := (XYXAvoid.embedsMask_iff_nonempty_emb (XYXAvoid.min7Masks i) c).mp he
    rw [← min7Masks_eq i] at hne
    exact ⟨i, (emb_iff_lib (min7Graph i) (maskToDigraph c)).mpr hne⟩

private theorem isBelowMax5_iff (c : Mask4) : isBelowMax5 c ↔ XYXAvoid.isBelowMax5 c := by
  constructor
  · rintro ⟨j, he⟩
    refine ⟨j, (XYXAvoid.embedsMask_iff_nonempty_emb c (XYXAvoid.max5Masks j)).mpr ?_⟩
    rw [← max5Masks_eq j]
    exact (emb_iff_lib (maskToDigraph c) (max5Graph j)).mp he
  · rintro ⟨j, he⟩
    have hne := (XYXAvoid.embedsMask_iff_nonempty_emb c (XYXAvoid.max5Masks j)).mp he
    rw [← max5Masks_eq j] at hne
    exact ⟨j, (emb_iff_lib (maskToDigraph c) (max5Graph j)).mpr hne⟩

private theorem avoidableClasses4_eq : avoidableClasses4 = XYXAvoid.avoidableClasses4 := by
  ext c
  simp only [avoidableClasses4, XYXAvoid.avoidableClasses4, Finset.mem_filter,
    nonemptyClasses4_eq, isAboveMin7_iff]

private theorem unavoidableClasses4_eq : unavoidableClasses4 = XYXAvoid.unavoidableClasses4 := by
  ext c
  simp only [unavoidableClasses4, XYXAvoid.unavoidableClasses4, Finset.mem_filter,
    nonemptyClasses4_eq, isAboveMin7_iff]

private theorem avoids_iff_lib {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) :
    AvoidsDigraphInf G W ↔ XYXAvoid.AvoidsDigraphInf (toLibG G) W := Iff.rfl

private theorem occurs_iff_lib {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) :
    OccursDigraphInf G W ↔ XYXAvoid.OccursDigraphInf (toLibG G) W := Iff.rfl

private theorem avoidable2_iff_lib {V : Type*} (G : LooplessDigraph V) :
    Avoidable2 G ↔ XYXAvoid.Avoidable2 (toLibG G) := Iff.rfl

private theorem min7PairCompatible_iff_lib (i j : Fin 7) :
    min7PairCompatible i j ↔ XYXAvoid.min7PairCompatible i j := by
  unfold min7PairCompatible XYXAvoid.min7PairCompatible
  have hi : toLibG (min7Graph i) = XYXAvoid.min7Graph i := by
    change XYXAvoid.maskToDigraph (min7Masks i) = XYXAvoid.maskToDigraph (XYXAvoid.min7Masks i)
    rw [min7Masks_eq i]
  have hj : toLibG (min7Graph j) = XYXAvoid.min7Graph j := by
    change XYXAvoid.maskToDigraph (min7Masks j) = XYXAvoid.maskToDigraph (XYXAvoid.min7Masks j)
    rw [min7Masks_eq j]
  constructor
  · rintro ⟨W, h1, h2⟩
    exact ⟨W, hi ▸ (avoids_iff_lib _ _).mp h1, hj ▸ (avoids_iff_lib _ _).mp h2⟩
  · rintro ⟨W, h1, h2⟩
    exact ⟨W, (avoids_iff_lib _ _).mpr (hi.symm ▸ h1), (avoids_iff_lib _ _).mpr (hj.symm ▸ h2)⟩

/-! ### Compared main results (8 of 8 proved main results) -/

/-- Classification: a loopless 4-vertex digraph is 2-avoidable iff one of the 7 minimal
digraphs `S1, G2, G3, G4, G5, G6, S10` embeds into it. -/
theorem four_var_classification_uncond (G : LooplessDigraph (Fin 4)) :
    Avoidable2 G ↔ ∃ i : Fin 7, Nonempty (DigraphEmb (min7Graph i) G) := by
  have h := XYXAvoid.four_var_classification_uncond (toLibG G)
  constructor
  · intro ha
    rcases h.mp ha with ⟨i, he⟩
    have hi : toLibG (min7Graph i) = XYXAvoid.min7Graph i := by
      change XYXAvoid.maskToDigraph (min7Masks i) = XYXAvoid.maskToDigraph (XYXAvoid.min7Masks i)
      rw [min7Masks_eq i]
    exact ⟨i, (emb_iff_lib (min7Graph i) G).mpr (hi.symm ▸ he)⟩
  · rintro ⟨i, he⟩
    have hi : toLibG (min7Graph i) = XYXAvoid.min7Graph i := by
      change XYXAvoid.maskToDigraph (min7Masks i) = XYXAvoid.maskToDigraph (XYXAvoid.min7Masks i)
      rw [min7Masks_eq i]
    exact h.mpr ⟨i, hi ▸ (emb_iff_lib (min7Graph i) G).mp he⟩

/-- No loopless 4-vertex digraph with at most 8 arcs is 2-avoidable. -/
theorem four_var_le8_unavoidable_uncond (m : Mask4) (h8 : arcCount m.val ≤ 8) :
    ¬ Avoidable2 (maskToDigraph m) :=
  XYXAvoid.four_var_le8_unavoidable_uncond m h8

/-- Every mask lies above `min7` or below `max5`, and never both. -/
theorem lem_mask_dichotomy_complete (m : Mask4) :
    (isAboveMin7 m ∨ isBelowMax5 m) ∧ ¬ (isAboveMin7 m ∧ isBelowMax5 m) := by
  simpa only [isAboveMin7_iff, isBelowMax5_iff] using XYXAvoid.lem_mask_dichotomy_complete m

/-- There are 217 non-empty and 218 total `S_4` classes of loopless 4-vertex digraphs. -/
theorem lem_card_classes_complete :
    nonemptyClasses4.card = 217 ∧ allClasses4.card = 218 := by
  rw [nonemptyClasses4_eq, allClasses4_eq]
  exact XYXAvoid.lem_card_classes_complete

/-- Exactly 12 classes are 2-avoidable, 205 are not, and 6 avoidable classes have 9 arcs. -/
theorem lem_card_avoidable_complete :
    avoidableClasses4.card = 12 ∧
    unavoidableClasses4.card = 205 ∧
    (avoidableClasses4.filter (fun c => arcCount c.val = 9)).card = 6 ∧
    (letI := Classical.decPred (fun c : Mask4 => Avoidable2 (maskToDigraph c))
     (nonemptyClasses4.filter (fun c => Avoidable2 (maskToDigraph c))).card = 12) ∧
    (letI := Classical.decPred (fun c : Mask4 => ¬ Avoidable2 (maskToDigraph c))
     (nonemptyClasses4.filter (fun c => ¬ Avoidable2 (maskToDigraph c))).card = 205) ∧
    (letI := Classical.decPred (fun c : Mask4 => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))
     (nonemptyClasses4.filter (fun c => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))).card = 6) := by
  have h := XYXAvoid.lem_card_avoidable_complete
  refine ⟨by rw [avoidableClasses4_eq]; exact h.1,
    by rw [unavoidableClasses4_eq]; exact h.2.1,
    by rw [avoidableClasses4_eq]; exact h.2.2.1,
    ?_, ?_, ?_⟩
  · rw [nonemptyClasses4_eq]
    have heq :
        (letI := Classical.decPred (fun c : Mask4 => Avoidable2 (maskToDigraph c))
         XYXAvoid.nonemptyClasses4.filter (fun c => Avoidable2 (maskToDigraph c))) =
        (letI := Classical.decPred (fun c : Mask4 => XYXAvoid.Avoidable2 (XYXAvoid.maskToDigraph c))
         XYXAvoid.nonemptyClasses4.filter (fun c => XYXAvoid.Avoidable2 (XYXAvoid.maskToDigraph c))) := by
      ext c
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => Iff.rfl
    exact (congrArg Finset.card heq).trans h.2.2.2.1
  · rw [nonemptyClasses4_eq]
    have heq :
        (letI := Classical.decPred (fun c : Mask4 => ¬ Avoidable2 (maskToDigraph c))
         XYXAvoid.nonemptyClasses4.filter (fun c => ¬ Avoidable2 (maskToDigraph c))) =
        (letI := Classical.decPred (fun c : Mask4 => ¬ XYXAvoid.Avoidable2 (XYXAvoid.maskToDigraph c))
         XYXAvoid.nonemptyClasses4.filter (fun c => ¬ XYXAvoid.Avoidable2 (XYXAvoid.maskToDigraph c))) := by
      ext c
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => Iff.rfl
    exact (congrArg Finset.card heq).trans h.2.2.2.2.1
  · rw [nonemptyClasses4_eq]
    have heq :
        (letI := Classical.decPred (fun c : Mask4 => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))
         XYXAvoid.nonemptyClasses4.filter (fun c => arcCount c.val = 9 ∧ Avoidable2 (maskToDigraph c))) =
        (letI := Classical.decPred (fun c : Mask4 => XYXAvoid.arcCount c.val = 9 ∧ XYXAvoid.Avoidable2 (XYXAvoid.maskToDigraph c))
         XYXAvoid.nonemptyClasses4.filter (fun c => XYXAvoid.arcCount c.val = 9 ∧ XYXAvoid.Avoidable2 (XYXAvoid.maskToDigraph c))) := by
      ext c
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => Iff.rfl
    exact (congrArg Finset.card heq).trans h.2.2.2.2.2

/-- Soundness of the freeze-or-desubstitute descent checker. -/
theorem freeze_or_desub_soundness {V α State : Type*} [Fintype V]
    (G : LooplessDigraph V) (W : ℕ → α)
    (freeVars : State → ℕ) (Sat : State → ℕ → Prop) (Cert : Set State) (s₀ : State)
    (hstart : s₀ ∈ Cert)
    (hinit : ∀ h : V → List α, (∀ v, h v ≠ []) →
      (∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W) →
      Sat s₀ (occMeasure h))
    (hclosed : ∀ s ∈ Cert, ∀ μ : ℕ, Sat s μ →
      (∃ s' ∈ Cert, freeVars s' < freeVars s ∧ ∃ μ' : ℕ, Sat s' μ') ∨
      (∃ s' ∈ Cert, freeVars s' = freeVars s ∧ ∃ μ' < μ, Sat s' μ')) :
    AvoidsDigraphInf G W :=
  XYXAvoid.freeze_or_desub_soundness (toLibG G) W freeVars Sat Cert s₀ hstart hinit hclosed

/-- Boundary certificates: `M1..M5` are not 2-avoidable, and the 13 avoidance pairs for
`W_alpha`, `W_beta`, `W_gamma`, `W_sigma` hold. -/
theorem prop_boundary_certs_uncond :
    (∀ j : Fin 5, ¬ Avoidable2 (max5Graph j)) ∧
    (AvoidsDigraphInf S1_graph W_alpha ∧ AvoidsDigraphInf G2_graph W_alpha ∧
     AvoidsDigraphInf G3_graph W_alpha ∧ AvoidsDigraphInf G4_graph W_alpha ∧
     AvoidsDigraphInf G6_graph W_alpha) ∧
    (AvoidsDigraphInf G4_graph W_beta ∧ AvoidsDigraphInf G5_graph W_beta ∧
     AvoidsDigraphInf G6_graph W_beta) ∧
    (AvoidsDigraphInf S1_graph W_gamma ∧ AvoidsDigraphInf G6_graph W_gamma ∧
     AvoidsDigraphInf S10_graph W_gamma) ∧
    (AvoidsDigraphInf S1_graph W_sigma ∧ AvoidsDigraphInf S10_graph W_sigma) := by
  have h := XYXAvoid.prop_boundary_certs_uncond
  rw [W_alpha_eq, W_beta_eq, W_gamma_eq, W_sigma_eq]
  refine ⟨fun j => ?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hj : toLibG (max5Graph j) = XYXAvoid.max5Graph j := by
    change XYXAvoid.maskToDigraph (max5Masks j) = XYXAvoid.maskToDigraph (XYXAvoid.max5Masks j)
    rw [max5Masks_eq j]
  rw [avoidable2_iff_lib, hj]
  exact h.1 j

/-- Joint avoidance: no binary word avoids all 7 minimal classes, the exact pair compatibility
graph, the 3-word cover by `W_alpha, W_beta, W_gamma`, and no 2 words suffice. -/
theorem prop_joint_avoidance_uncond :
    (∀ W : ℕ → Bool, ∃ i : Fin 7, OccursDigraphInf (min7Graph i) W) ∧
    (∀ i j : Fin 7, min7PairCompatible i j ↔
      ¬ ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
         (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
         (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
         (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4) ∨
         (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨
         (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) ∨
         (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1))) ∧
    (∀ i : Fin 7,
      AvoidsDigraphInf (min7Graph i) W_alpha ∨
      AvoidsDigraphInf (min7Graph i) W_beta ∨
      AvoidsDigraphInf (min7Graph i) W_gamma) ∧
    (∀ W₁ W₂ : ℕ → Bool, ¬ ∀ i : Fin 7,
      AvoidsDigraphInf (min7Graph i) W₁ ∨ AvoidsDigraphInf (min7Graph i) W₂) := by
  have h := XYXAvoid.prop_joint_avoidance_uncond
  rw [W_alpha_eq, W_beta_eq, W_gamma_eq]
  have hmin : ∀ i : Fin 7, toLibG (min7Graph i) = XYXAvoid.min7Graph i := fun i => by
    change XYXAvoid.maskToDigraph (min7Masks i) = XYXAvoid.maskToDigraph (XYXAvoid.min7Masks i)
    rw [min7Masks_eq i]
  refine ⟨fun W => ?_, fun i j => ?_, fun i => ?_, fun W₁ W₂ => ?_⟩
  · rcases h.1 W with ⟨i, hi⟩
    exact ⟨i, (occurs_iff_lib _ _).mpr ((hmin i).symm ▸ hi)⟩
  · rw [min7PairCompatible_iff_lib]
    exact h.2.1 i j
  · rcases h.2.2.1 i with ha | hb | hc
    · exact Or.inl ((avoids_iff_lib _ _).mpr ((hmin i).symm ▸ ha))
    · exact Or.inr (Or.inl ((avoids_iff_lib _ _).mpr ((hmin i).symm ▸ hb)))
    · exact Or.inr (Or.inr ((avoids_iff_lib _ _).mpr ((hmin i).symm ▸ hc)))
  · intro hall
    exact h.2.2.2 W₁ W₂ (fun i =>
      (hall i).elim
        (fun h1 => Or.inl ((hmin i) ▸ (avoids_iff_lib _ _).mp h1))
        (fun h2 => Or.inr ((hmin i) ▸ (avoids_iff_lib _ _).mp h2)))

end XYXAvoid.Challenge
