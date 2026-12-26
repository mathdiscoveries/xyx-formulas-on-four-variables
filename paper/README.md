# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact replay of the numbers that the four-variable xyx-formula paper takes from here. | Sections 1, 2, 3, 4, 7 | 17 s |
| `paper/figures/make_boundary_digraphs.py` | Render all 7 minimal 2-avoidable and 5 maximal unavoidable 4-vertex digraphs (300 DPI). | not named in the text | 2 s |
| `paper/figures/make_discovery_architecture.py` | Render Section 1 Discovery & Proof Architecture schematic (300 DPI) for Draft 4. | not named in the text | 1 s |
| `paper/figures/make_hero_xyx_formulas_on_four_variables.py` | Render the 3-panel panoramic Page-1 hero figure for xyx-formulas-on-four-variables. | not named in the text | 1 s |
| `paper/figures/make_trees_and_narayana.py` | Render exhaustive death-tree profiles (M1..M5 + joint 7) and compatibility clique cover (300 DPI). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-25-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6d2e3568d62f5cdcfcecf9569e499b759b55f7ba6468ffce2c994d2b9d1ffaa4`; of this copy: `f005e02f02216dda51423cd6be026a26ed503dd6cedd02c327aeb392daf8ce39`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
