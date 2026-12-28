# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float computation driver for Cerny synchronizing automata. | Section 6 | 22 s |
| `paper/figures/make_figures.py` | Generate all four 300-DPI figures for Draft 3 of the Cerny automata manuscript. | Section 6 | 20 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/verifiers/cerny_certificates.py` | Deterministic zero-float exact verifiers for Cerny synchronizing automata. | Section 6 | used by `compute.py`, `figures/make_figures.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Exact rational coupled Shitov LP solves (n <= 40, Abel bridge 25 <= n <= 1101, analytic Regime A--C dual n >= 843) and discrete Lemma 10 / telescoping bounds yield crossovers 15/25, 361/415, and 42/58. | by the program, not in Lean | `paper/verifiers/cerny_certificates.py` |
| Exhaustive arbitrary-alphabet classification at n = 3 (11,193,343 nonempty orbits; 15 at rt = 4, 4 irreducible) and n = 4 upper tail rt >= 8 (12 at rt = 9 [4 irreducible] and 447 at rt = 8 [26 irreducible]; no histogram below rt = 8) together with the 8-sporadic (3 <= n <= 6) non-Cerny minimal extremal profiles (all 8 sporadic profiles proved unconditionally in pure-kernel Lean 4). | by the program, not in Lean | `paper/verifiers/cerny_certificates.py` |
| Exhaustive S_n x S_2 canonical BFS censuses through n = 5 (10,180 SC binary avoiding classes at n = 5, max at = 8; 34,265 binary synchronizing classes at n = 5) and for 3 <= n <= 6 (4,129 binary Eulerian classes at n = 6, max rt = 14). | by the program, not in Lean | `paper/verifiers/cerny_certificates.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `verifiers/cerny_certificates.out`.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-28-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `04fd022253834bce856796c7b403372d149d3d49617915c8c90044d097c0ffd8`; of this copy: `eb99279f927dc0bd23599151f4aa53b00bc9f9eb8c42131c171464922b7ea937`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
