# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-float computation driver for Cerny synchronizing automata. | Section 6 | 22 s |
| `paper/figures/make_figures.py` | Generate all four 300-DPI figures for Draft 3 of the Cerny automata manuscript. | Section 6 | 20 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/verifiers/cerny_certificates.py` | Deterministic zero-float exact verifiers for Cerny synchronizing automata. | Section 6 | used by `compute.py`, `figures/make_figures.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Exact rational coupled Shitov LP solves (n <= 40, Abel bridge 25 <= n <= 1101, analytic Regime A--C dual n >= 843) and discrete Lemma 10 / telescoping bounds yield crossovers 15/25, 361/415, and 42/58. | The full claim relies on a certificate. Deterministic zero-float integer/Fraction verification in cerny_certificates.py (LP duals and discrete sweeps). | `paper/verifiers/cerny_certificates.py` (Self-contained zero-float integer/Fraction exact verifier covering coupled Shitov LP (n <= 40 + Abel bridge), discrete crossovers, binary avoiding (n <= 5), binary Eulerian (3 <= n <= 6), general binary (n <= 5), and arbitrary-alphabet (n = 3, 4) orbit spectra) |
| Exhaustive arbitrary-alphabet classification at n = 3 (11,193,343 nonempty orbits; 15 at rt = 4, 4 irreducible) and n = 4 upper tail rt >= 8 (12 at rt = 9 [4 irreducible] and 447 at rt = 8 [26 irreducible]; no histogram below rt = 8) together with the 8-sporadic (3 <= n <= 6) non-Cerny minimal extremal profiles (all 8 sporadic profiles proved unconditionally in pure-kernel Lean 4). | The full claim relies on a certificate. Partial Lean result: `CernyAutomata.b3_full_profile, CernyAutomata.t31_full_profile, CernyAutomata.t32_full_profile, CernyAutomata.cpr4_full_profile, CernyAutomata.t41_full_profile, CernyAutomata.t42_full_profile, CernyAutomata.roman5_full_profile, CernyAutomata.kari6_corank_profile, CernyAutomata.kari6_comp_ext_avoid_profile`. Deterministic integer Burnside and backtracking orbit audit in cerny_certificates.py for n = 3 (11,193,343 orbits) and n = 4 arbitrary-alphabet spectra; all 8 sporadic extremal profiles (B_3, T_{3,1}, T_{3,2}, CPR_4, T_{4,1}, T_{4,2}, R_5, K_6) are kernel-proved in Lean 4. | `paper/verifiers/cerny_certificates.py` (Self-contained zero-float integer/Fraction exact verifier covering coupled Shitov LP (n <= 40 + Abel bridge), discrete crossovers, binary avoiding (n <= 5), binary Eulerian (3 <= n <= 6), general binary (n <= 5), and arbitrary-alphabet (n = 3, 4) orbit spectra) |
| Exhaustive S_n x S_2 canonical BFS censuses through n = 5 (10,180 SC binary avoiding classes at n = 5, max at = 8; 34,265 binary synchronizing classes at n = 5) and for 3 <= n <= 6 (4,129 binary Eulerian classes at n = 6, max rt = 14). | The full claim relies on a certificate. Deterministic integer subset-BFS canonical enumeration in cerny_certificates.py. | `paper/verifiers/cerny_certificates.py` (Self-contained zero-float integer/Fraction exact verifier covering coupled Shitov LP (n <= 40 + Abel bridge), discrete crossovers, binary avoiding (n <= 5), binary Eulerian (3 <= n <= 6), general binary (n <= 5), and arbitrary-alphabet (n = 3, 4) orbit spectra) |

The paper lists these external checks.

- `paper/verifiers/cerny_certificates.py` checks the hypothesis Finite-n coupled LP (n <= 40, crossovers 15/25) + Abel bridge (25..1101), Lemma 10 / telescoping crossovers (361/415, 42/58), canonical S_n x S_2 avoiding (n <= 5; 10,180 classes at n = 5), Eulerian (3 <= n <= 6; 4,129 classes at n = 6), and general binary (n <= 5; 34,265 classes at n = 5) censuses, plus arbitrary-alphabet n = 3 (11,193,343 nonempty orbits; 15 at rt = 4, 4 irreducible) and n = 4 upper tail rt >= 8 (12 at rt = 9 [4 irreducible] and 447 at rt = 8 [26 irreducible]) spectra (while all 8 sporadic extremal profiles n = 3..6 and all four universal binary sink maxima for n = 2, 3, 4, 5 [1, 3, 6, 9] are proved unconditionally in pure-kernel Lean 4).

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `verifiers/cerny_certificates.out`.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-31-v6 of the paper.
<!-- edition folder 2026-12-31-v8 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `04fd022253834bce856796c7b403372d149d3d49617915c8c90044d097c0ffd8`; of this copy: `eb99279f927dc0bd23599151f4aa53b00bc9f9eb8c42131c171464922b7ea937`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
