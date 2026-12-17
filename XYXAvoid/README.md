# `XYXAvoid`: module guide

Lean 4 (`v4.35.0`) and Mathlib library behind the four-variable `xyx`-formula classification. The package README one level up lists the 8 compared theorems and how to build them; this file maps the modules.

## Definitions and framework

| Module | Contents |
|---|---|
| `Basic.lean` | Factors of finite and infinite words, `xyx`-formula occurrences of a loopless digraph (`OccursDigraph`, `OccursDigraphInf`, `AvoidsDigraphInf`, `Avoidable2`), digraph homomorphisms and embeddings, and monotonicity of 2-avoidability under them (Ochem and Rosenfeld, Lemma 18). |
| `Morphisms.lean` | Prolongable morphisms and their fixed points (`applyMorph`, `iterMorph`, `fixedPoint`), and the morphic words `b5`, `U`, `nar`, `W_alpha`, `W_beta`, `W_gamma`. |
| `Census.lean` | The 12-bit encoding `Mask4 := Fin 4096` of loopless digraphs on `Fin 4`, the `S_4` action and canonical forms, the 217 non-empty isomorphism classes, the 7 minimal digraphs `min7Graph` and the 5 maximal digraphs `max5Graph`. |
| `Descent.lean` | Prefix and suffix code injectivity, unique decipherability on factors, and well-founded descent soundness, including the general two-move lexicographic descent `freeze_or_desub_soundness` (Lemma 6 of the paper). The concrete certificates in `MaxLeanNar*.lean` and `MaxLeanSigma*.lean` carry their own soundness arguments and do not apply it. |
| `Tournaments.lean` | Binary decision trees showing that every binary word of length 17 contains the transitive tournament `TT 3` and the 3-cycle `C3`, with length-16 avoiding witnesses. |

## Kernel certificates

| Modules | Contents |
|---|---|
| `MaxLeanUnavoidBase.lean`, `MaxLeanM1.lean` to `MaxLeanM5.lean` | Two-sided factor-learning certificates showing that the 5 maximal digraphs `M1, ..., M5` are not 2-avoidable. |
| `MaxLeanNar*.lean` | Descent certificates showing that the three binary images `W_alpha`, `W_beta`, `W_gamma` of Narayana's word avoid their 11 assigned minimal digraphs. |
| `MaxLeanSigma*.lean` | Descent certificates showing that the fixed point `W_sigma` of `0 ↦ 001011`, `1 ↦ 0011001` avoids `S1` and `S10`. |
| `MaxLeanPair*.lean` | Certificates that the 7 pairs `(S1, G5)`, `(G2, G5)`, `(G3, G5)`, `(G2, S10)`, `(G3, S10)`, `(G4, S10)`, `(G5, S10)` are jointly unavoidable. |

## Assembly and audit

| Module | Contents |
|---|---|
| `MaxLean.lean` | Assembles the certificates into the unconditional classification. |
| `FourVariables.lean` | The 8 compared theorems (Theorem 1, Corollary 2, Proposition 3, Lemmas 4 to 6, Propositions 7 and 8 of the paper). |
| `ChallengeBridge.lean` | Bridges the 8 compared theorems from `FourVariables.lean` to the standalone Mathlib-only `Challenge.lean` surface, re-exported by `Solution.lean`. |
| `FewestFragments.lean` | The minimum-fragment threshold, assembled from a smaller import closure that omits the Narayana and pair modules. |
| `Verify.lean` | `#print axioms` audit covering the 635 public theorems and lemmas explicitly listed in `Verify.lean` across the `XYXAvoid` library. |
| `VerifyFourVariables.lean` | Narrower `#print axioms` audit of 626 declarations, importing only `FourVariables.lean`. Every one of them is also listed in `Verify.lean`, which adds the 8 compared theorems of `ChallengeBridge.lean` and `sigmaS1P5_t1_exists`; `Verify.lean` is the full audit entrypoint. |
| `Sanity.lean` | 118 sanity theorems, built separately with `lake build XYXAvoid.Sanity`: hypothesis-satisfiability witnesses for the 4 quantified compared theorems, and positive and negative calibration tests for the definitions in `Challenge.lean`. |

Every declaration depends only on subsets of `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.
