# Complete Classification of 2-Avoidable Four-Variable $xyx$-Formulas

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of **all 8 of 8 main results** of the companion paper (**6 of 6** abstract claims; **8** theorems compared in `Challenge.lean` / `Solution.lean`; **635** declarations checked by `XYXAvoid/Verify.lean`; `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Conjecture 9 of the paper (rigidity for $F_{G_3}$) is open and is not counted.

- **Companion result page and preprint:** https://mathdiscoveries.org/results/xyx-formulas-on-four-variables
- **Author:** Tyler B. Hughes. AI systems generated and checked this work.
- **Review status:** Unrefereed. No human mathematician has yet refereed the proof.

## The problem

An $xyx$-formula of a loopless digraph $G$ assigns the fragment $XYX$ to each arc $X \to Y$. It is 2-avoidable when some infinite binary word contains no occurrence of it, that is, no assignment of non-empty binary words to the variables places every fragment as a factor. Ochem and Rosenfeld (2021) proved the complete 12-arc digraph on 4 vertices 2-avoidable and asked whether some $xyx$-formula on 4 variables with fewer fragments is 2-avoidable.

## Compared theorems (`Challenge.lean` / `Solution.lean`)

1. **Theorem 1** (`four_var_classification_uncond`): a loopless 4-vertex digraph is 2-avoidable if and only if one of the 7 minimal digraphs $S_1, G_2, G_3, G_4, G_5, G_6, S_{10}$ embeds into it.
2. **Corollary 2** (`four_var_le8_unavoidable_uncond`): no loopless 4-vertex digraph with at most 8 arcs is 2-avoidable.
3. **Proposition 3** (`lem_mask_dichotomy_complete`): every 12-bit mask lies above one of the 7 minimal digraphs or below one of the 5 maximal digraphs $M_1, \dots, M_5$, and never both.
4. **Lemma 4** (`lem_card_classes_complete`): 217 non-empty and 218 total isomorphism classes.
5. **Lemma 5** (`lem_card_avoidable_complete`): 12 classes are 2-avoidable (6 of them with 9 arcs) and 205 are not.
6. **Lemma 6** (`freeze_or_desub_soundness`): general soundness of the two-move (freeze or desubstitute) descent, by lexicographic induction on (free-variable count, occurrence measure). The concrete avoidance certificates of Proposition 7 do not apply this theorem; each has its own soundness argument. The Narayana-image certificates go through `nar_table_unsat_of_cert` (strong induction on the variable length, in `XYXAvoid/MaxLeanNarBase.lean`). The fixed-point certificates use lexicographic induction on `(stateMeasure, freeCount)` (in `XYXAvoid/MaxLeanSigmaBase.lean`).
7. **Proposition 7** (`prop_boundary_certs_uncond`): $M_1, \dots, M_5$ are not 2-avoidable; the three Narayana images $\alpha(\mathrm{nar})$, $\beta(\mathrm{nar})$, $\gamma(\mathrm{nar})$ avoid their 11 assigned minimal digraphs, and the fixed point of $0 \mapsto 001011$, $1 \mapsto 0011001$ avoids $S_1$ and $S_{10}$.
8. **Proposition 8** (`prop_joint_avoidance_uncond`): no binary word avoids all 7 minimal classes, exactly 7 of the 21 pairs are jointly unavoidable, and 3 binary words are necessary and sufficient to cover all 7 classes.

`Challenge.lean` is self-contained over Mathlib alone (zero imports from `XYXAvoid`), and `XYXAvoid/ChallengeBridge.lean` (re-exported by `Solution.lean`) bridges every compared theorem verbatim from `XYXAvoid.FourVariables`.

## Building and verifying locally

```sh
lake build Challenge Solution XYXAvoid.Verify
lake env lean XYXAvoid/Verify.lean
lake build XYXAvoid.Sanity
lake comparator --inadvisably-no-sandbox --config comparator.json
```

All 635 declarations in `XYXAvoid/Verify.lean` depend only on subsets of `[propext, Classical.choice, Quot.sound]`.

`XYXAvoid/Sanity.lean` is built separately: its 118 theorems are hypothesis-satisfiability witnesses for the 4 quantified compared theorems, plus positive and negative calibration tests for the definitions in `Challenge.lean`. The last command replays the Palomar Comparator check of `Solution.lean` against `Challenge.lean` for the 8 theorems listed in `comparator.json`; it needs the Palomar Comparator tool installed locally. Independent Palomar Comparator verification takes place in the Palomar submission pipeline after submission.

## Prior work

- **Pascal Ochem and Matthieu Rosenfeld**, *"Avoidability of palindrome patterns"*, Electronic Journal of Combinatorics 28(1) (2021), #P1.4 (`https://doi.org/10.37236/9593`, arXiv:2005.05505): introduces $xyx$-formulas and their digraphs (Section 5), proves the complete 12-arc digraph on 4 vertices 2-avoidable (Theorem 23), and asks for fewer fragments (Section 7).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
- **Golnaz Badkobeh and Pascal Ochem**, *"More characterizations of morphic words"*, arXiv:2312.10757 (2023): read in full. Recalls two formulas that polynomially many binary words avoid although infinitely many factor sets occur, which is why the rigidity conjecture of the paper is kept as a conjecture.
- **Pascal Ochem and Matthieu Rosenfeld**, *"Avoidability of formulas with two variables"*, Electronic Journal of Combinatorics 24(4) (2017), #P4.30 (`https://doi.org/10.37236/6536`, arXiv:1606.03955): abstract and metadata read only. Treats avoidability of formulas with two variables.
- **Guilhem Gamard, Pascal Ochem, Gwenaël Richomme and Patrice Séébold**, *"Avoidability of circular formulas"*, Theoretical Computer Science 726 (2018), 1-4 (`https://doi.org/10.1016/j.tcs.2017.11.014`, arXiv:1610.04439): abstract and metadata read only. Treats avoidability of circular formulas.
- **Pascal Ochem, Matthieu Rosenfeld**, *"On some interesting ternary formulas"* ([arXiv:1706.03233](https://arxiv.org/abs/1706.03233))
- **James D. Currie, Lucas Mol and Narad Rampersad**, *"Avoidance bases for formulas with reversal"*, Theoretical Computer Science 738 (2018), 25-41 (arXiv:1711.08025): abstract and metadata read only. Treats avoidance bases for formulas with reversal.
- **Jeffrey Shallit**, *"The Narayana Morphism and Related Words"*, arXiv:2503.01026 (2025): read in full. Studies Narayana's word, whose three binary images give the avoiding words used here.
- **Pascal Ochem**, *"The avoidability indices of formulas"* ([arXiv:2612.26006](https://arxiv.org/abs/2612.26006))
- **Pascal Ochem**, *"Undecidability of binary avoidability for triples of distinct variables"* ([arXiv:2612.33867](https://arxiv.org/abs/2612.33867))
