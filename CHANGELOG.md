# Changelog

All notable changes to the records, the Atlas and the library of bricks. Newest first. Dates are the day the version was produced.

## v23 — 2026-11-29
- **Atlas v23.** 3,304 of the 6,426 rows improve on v22; none decreases. 68 of the 335 rows of the 3-colour 11–15 sheet improve. Origin counts after v23: Published 75; Published (deduced) 152; Published bricks + theorems 1,777; Our bricks + published 4,039; Our bricks 383; Tabu 0; total 6,426. The v22 label "Our bricks (Paley-doubling atoms, Nov 2026)" (109 unchanged rows) is written "Our bricks"; the detail stays in the Calculation column. The Tabu rows R(4,4,6) and R(4,5,5) are now "Our bricks": the new atoms (4,4,6 ; 203) and (4,5,5 ; 267) beat the tabu values.
- **Library.** `library/Atome_Modele.txt` (= `atomes.txt`): 597 atoms, 58 templates, 2 shifted templates. 97 atoms are certified by the Lean theorems in `theory/` (64 septuplings, 33 quadruplings); 36 of them are giant atoms (up to 49,924 vertices) whose direct search was not done. The largest atom checked directly is 7,910 vertices.
- **Records (nine headline values, see `atlas/Our_records.csv`):** R(5,5,5,5,5) ≥ 46,298 (v22: 44,338); R(3,4,5,5) ≥ 930 (770); R(3,5,6) ≥ 197 (192); R(3,5,7) ≥ 277 (267); R(4,5,5) ≥ 268 (241); R(3,4,5,6) ≥ 1,316 (1,065); R(4,4,5) ≥ 159 (154); R7(5) ≥ 4,537,050 (4,344,970). R(3,5,5) ≥ 147 is unchanged.
- **Other rows of the note with the published value exceeded:** R(3,4,8) ≥ 195; R(3,4,9) ≥ 252; R(5,5,5) ≥ 474; R(6,6,6) ≥ 1,130; R(3,5,5,5) ≥ 1,596; R(5,5,5,5) ≥ 4,253; R(6,6,6,6,6) ≥ 264,054; R(5,5,5,5,5,5) ≥ 481,422.
- **Certificates (`records/`):** first-row certificates added for R(3,4,5,5), R(3,4,5,6), R(3,4,8), R(3,4,9), R(3,5,5,5), R(3,5,6), R(3,5,7), R(4,4,5), R(4,4,6), R(4,5,5), R(5,5,5), R(5,5,5,5), R(6,6,6). Checked with `tools/verify` and `tools/verify_linear0`. **Not yet in this package:** certificates for R(5,5,5,5,5) ≥ 46,298 and R7(5) ≥ 4,537,050. The v22 certificates remain in `records/`.
- **Lean.** `theory/Quadruplement.lean` and `theory/Septuplement.lean` (Lean 4 + Mathlib; the theorems used depend only on propext, Classical.choice and Quot.sound).
- **Not checked:** the septupling has not been compared with the literature. We do not claim it is new.

## v21 — 2026-11-10
- New template (4,9) of width 157 (prototype atom (4,9; 68), t = 21; previous 151), rebuilt and verified (joker rule, chains, composition with an edge); 8 rows improved: R(4,9,9,9) ≥ 87,585; R(4,4,4,4,9) ≥ 19,725; R(4,6,6,9,9,9) ≥ 20,494,524; R(4,9,9,9,9,9) ≥ 112,195,581; R(3,4,4,4,4,4,9) ≥ 374,741; R(4,4,4,4,6,6,9) ≥ 4,615,284; R(4,4,4,4,7,7,9) ≥ 9,289,736; R(4,4,4,4,9,9,9) ≥ 25,266,921. Template (5,9) of width 300 added to the library (not better than 313).

## v20 — 2026-11-10
- New template (4,9) of width 151 (Modeles_symetriques; previous 149), added to the library; 3 rows improved: R(4,4,4,4,9) ≥ 19,095; R(3,4,4,4,4,10) ≥ 76,377; R(4,4,4,4,6,6,9) ≥ 4,467,864.

## v19 — 2026-11-10
- New circulant atom (6,7; 104) (Circulants_cooperatifs), replacing (6,7; 102) in the library; 5 rows improved: R(6,6,6,7) ≥ 24,204; R(6,7,7,7) ≥ 48,716; R(6,6,6,6,6,7) ≥ 5,663,370; R(6,6,6,7,7,7) ≥ 11,399,345; R(6,7,7,7,7,7) ≥ 22,944,497. Summary: 238 rows ours, 114 "Our bricks".

## v18 — 2026-11-10
- Upper bounds: the divisibility rule is generalised to cliques of every size m (the number of K_m of colour i0 in a critical colouring on P − 1 vertices with nested regular neighbourhoods, (P − 1)·s1···s(m−1)/m!, must be an integer). 6,079 rows decrease slightly; the published bounds used as checks are unchanged. Our own extension of Boza's argument, not independently reviewed. `tools/upper_bounds.py` updated.

## v17 — 2026-11-10
- New sheet "Upper bounds" in the Atlas (and `atlas/Upper_bounds_2-7_colours.csv`, `tools/upper_bounds.py`): for every row the lowest upper bound derivable from published results (survey rev. 18 two-colour tables; R(3,3,3) = 17; R(3,3,4) = 30; R(3,3,3,3) ≤ 61, Tatarević 2026 preprint) with the Greenwood–Gleason recursion, its parity refinement and the divisibility-by-3 rule of Boza (arXiv:2603.10851). Checked against the published R(3,3,5) ≤ 57, R(3,4,4) ≤ 77, R(3,3,3,4) ≤ 149, R(4,4,4) ≤ 229, R(3,4,5) ≤ 157, R(3,3,6) ≤ 91. The two-colour seeds were copied by hand and may contain copying errors; R(3,3,3,3) ≤ 61 is a computer-assisted preprint (the survey still has 62).

## v16 — 2026-11-07
- New atom (3,4,6 ; 113), circulant, found by a quasi-periodic search (the colour of a length is read from the position of two integrated phases on a torus; `tools/search/quasi_periodic_search.py`). R(3,4,6) ≥ 114 (the published value, 117, is higher); one Atlas row improves: R(3,3,3,4,6) ≥ 1,124 (was 1,114). Atlas v16 replaces v15; the library has 66 atoms.

## v15 — 2026-11-07
- New method: colourings invariant under multiplication by i on rings of Gaussian integers Z[i]/(m) (see README, Methods).
- **R(3,5,5) ≥ 147** (was 140, published 139): circulant atom (3,5,5 ; 146) found on Z[i]/(11+5i); it replaces the previous certificate (template × K2, 139 vertices). 52 Atlas rows improve, for example R(3,3,5,5) ≥ 438 (was 434), R(3,3,3,5,5) ≥ 1,454, R(3,5,5,5,5) ≥ 14,252.
- **R(4,4,5) ≥ 154** (was 149): non-linear colouring on Z_3 x Z_51 (153 vertices), found on Z[i]/(12+3i); new record, matrix in `records/`.
- Atlas v15 (replaces v14); the library has 65 atoms and the non-linear colouring (4,4,5 ; 153).

## v14.1 — 2026-11-06
- `theory/`: added a composition theorem for shifted templates with triangle-free added colours (complete proof, Rules R and T, corollary R(3,…,3,l_1,…,l_s) ≥ pq + t + 2) and `check_shifted_theorem.py`, which checks its hypotheses on the template (3,3 ; q = 10, t = 2) and verifies four compositions exhaustively.

## v14 — 2026-11-06
- Atlas v14: the S-templates of Ageron et al. 2021 (width 111 with four added colours, width 380 with five) are added to the library as Ramsey templates (3,3,3,3,3 ; m = 112, φ = 43) and (3,3,3,3,3,3 ; m = 381, φ = 148); both pass `tools/check_template.py`. In the source, one integer of the width-111 table was lost in the text extraction (49); it was restored in colour 1, and the template was verified independently (colour 4 would also be valid).
- 29 Atlas rows improve, all with at least four triangle-free colours: for example R(3,3,3,3,3,3,4) ≥ 3,153 (was 3,093), R(3,3,3,3,6,6) ≥ 11,145 (was 11,096), R(3,3,3,3,9,9) ≥ 62,316 (was 61,190), R(3,3,3,3,3,7,7) ≥ 76,530 (was 75,738). These rows are built from published bricks; they are not claimed as records.
- The library now has 64 atoms, 42 templates, 2 shifted templates.

## v13.2 — 2026-11-06
- Added `theory/`: a lemma on shifted templates for linear Ramsey graphs (base clique numbers are preserved when the template satisfies Rule R), with proof; `check_shifted_templates.py` checks Rule R on our two shifted templates (no violation) and the 803-vertex composition for R(3,3,3,3,7) ≥ 804.

## v13.1 — 2026-11-06
- Added `tools/check_template.py`: checks the defining conditions of a Rowley template (joker triangle-free, no forbidden clique in the periodic colouring). All five templates used by the records pass: (5,5,3 ; 99), (5,6,3 ; 136), (5,7,3 ; 188), (3,3,5,3 ; 112), (5,3 ; 10). README status of R₇(5) updated accordingly.

## v13 — 2026-11-06 (first public version of this repository)
- Eight records published with certificates: R(3,5,5) ≥ 140, R(3,5,6) ≥ 192, R(3,5,7) ≥ 267, R(4,5,5) ≥ 241, R(3,4,5,5) ≥ 770, R(3,4,5,6) ≥ 1065, R(5,5,5,5,5) ≥ 44,338, R₇(5) ≥ 4,344,970 (see README for the verification status of each).
- Atlas: three-colour sheet (limits up to 15) recomputed with the full library. New published colourings integrated: R(3,3,13) ≥ 232, R(3,3,14) ≥ 267, R(3,3,15) ≥ 278 (Dauth 2026, preprint, GitHub Lachy-Dauth/ramsey-neighbourhood-counting; verified here).
- Library: 64 atoms (58 parameter sets), 40 templates, 2 shifted templates, 19 non-linear colourings.

## Earlier versions (before the repository existed)
- v12: circulant atom (4,10 ; 91) found with multiplier symmetry (h = 27); 19 Atlas rows improved (for example R(4,6,6,10) ≥ 21,162).
- v11: published S(6) ≥ 537 (Chen, Zhu, Long 2026) integrated: R(3,3,3,3,3,3) ≥ 539.
- v10: circulant atom (3,3,6 ; 59); 19 Atlas rows improved (for example R(3,3,6,6,6) ≥ 13,674).
- v9 to v7: circulant atoms (4,10 ; 79), (4,10 ; 77), (4,10 ; 74); rows R(4,6,6,10), R(4,4,4,4,10), R(4,6,6,6,6,10), R(4,4,6,6,6,10) improved.
- v6: circulant atoms (3,4,5 ; 86) and (3,3,7 ; 81), published colourings of Exoo and Tatarevic (2015) integrated, three-colour sheet added.

## How to add an entry
Add a block at the top with the new version number and date, then one line per change: the new brick (parameters and size), the Atlas rows that improve (old value → new value), and any correction. Replace `atlas/` files and `library/` files with the new versions.
