# Changelog

All notable changes to the records, the Atlas and the library of bricks. Newest first. Dates are the day the version was produced.

## v26 — 2026-12-23
- **Library: 1,881 atoms** (v25: 691), 58 templates, 2 shifted templates (`library/Atome_Modele.txt`). 1,190 atoms are added from 1 to 23 December 2026: 975 cyclic atoms found by search (a colour of limit 3 or 4 added to a cyclic atom, doubling, or raising a limit; most of them found on the author's PC and re-verified here), 77 cyclic septuplings, 116 cyclic quadruplings, 22 atoms given by the pattern rule of 30 November and by rules found by a SAT search.
- **Atlas v26:** 2,043 rows rise over v25; none decreases. 3,994 of the 6,426 rows are above their v22 values (v25: 3,457); the 3 rows corrected in v24 remain below. 59 rows of the 3-colour 11–15 sheet rise. Origin counts: Published 72; Published (deduced) 130; Published bricks + theorems 1,403; Our bricks + published 4,410; Our bricks 411; total 6,426.
- **Values published for exactly the same parameters, now exceeded:** R(3,10,10) ≥ 2,607 (published: 2,481, value corrected by F. Rowley); R(4,4,4,4) ≥ 696 (published: 634, Radziszowski rev. 18 Table XIa); R(4,4,4,4,4,4,4) ≥ 175,710 (published: 160,024, Radziszowski rev. 18). Certificates in `records/`: `R_3_10_10_n2606_firstrow.txt` (`verify_linear0` (cliques through vertex 0)); `R_4_4_4_4_n695_firstrow.txt` (`verify`, `verify_linear0`); `R_6_6_6_n1132_firstrow.txt` (`verify`, `verify_linear0`); `R_5_5_5_5_n4312_firstrow.txt` (`verify_linear0` (cliques through vertex 0)).
- **Raised further:** R(6,6,6) ≥ 1,133 (v25: 1,130; published: 1,106); R(5,5,5,5) ≥ 4,313 (v25: 4,253; published: 4,073); R(6,6,6,6,6) ≥ 264,756 (v25: 264,054; published: 258,506).
- **Theorem-based deductions on the 11–15 sheet.** The deductions used in the Atlas sheet (quadrupling, Robertson's formula, monotonicity) are now applied on the 11–15 sheet too: 22 rows rise from published values alone, for example R(3,9,11) ≥ 2,321 = 4 × R(9,10) − 3. In the Atlas sheet, R(6,8,8) ≥ 3,265 and R(6,10,10) ≥ 9,025 now follow by monotonicity from R(5,8,8) and R(5,10,10), which v25 did not propagate.
- **Labels of the rows that rise:** a row whose new value follows from published values alone is labelled "Published (deduced)" (or "Published bricks + theorems"), whatever its v25 label; otherwise "Our bricks" and "Our bricks + published" are kept, "Published bricks + theorems" becomes "Our bricks + published" when its v25 value (without our bricks) exceeds the deduced value and "Our bricks" otherwise, and "Published" or "Published (deduced)" becomes "Our bricks" (see the Read me sheet).
- **Verification.** The atoms added from 14 December on were checked by the search program that found them and by `Verif_atomes.cpp` (an independent exhaustive search of the cliques through vertex 0, written on 16 December). 326 atoms (3,220 to 49,924 vertices) are theorem-certified only; 369 Atlas rows and 2 rows of the 11–15 sheet depend on them. The largest atom checked by direct search now has 23,702 vertices.
- Still pending: certificates for R(5,5,5,5,5) ≥ 46,298 and R7(5) ≥ 4,537,050. The septupling has not been compared with the literature. The new values are compared only with the survey (rev. 18) and Rowley's tables.

## v25 — 2026-11-30
- **Library: 691 atoms** (v24: 597), 58 templates, 2 shifted templates (`library/Atome_Modele.txt`). 94 atoms are added:
  - 32 cyclic atoms found by the searches of 30 November (a colour of limit 3 added to a cyclic atom, or doubling). 31 exceed our previous linear colourings; one is kept as a starting point. The 1,545 new atoms produced by these searches were all re-verified by an independent exhaustive clique search; the 32 filed were also checked by the Atelier.
  - 20 cyclic septuplings: one verified by direct search on two machines, one by direct search here, 18 theorem-only.
  - 42 cyclic quadruplings: 6 verified by direct search and by the projection proof, 29 by the projection proof only, 7 chained (their source atom is itself theorem-certified).
- **Atlas v25:** 531 rows rise over v24; none decreases. 3,457 of the 6,426 rows are above their v22 values (v24: 3,304); the 3 rows corrected in v24 remain below. 6 rows of the 3-colour 11–15 sheet rise. Origin counts: Published 75; Published (deduced) 149; Published bricks + theorems 1,642; Our bricks + published 4,175; Our bricks 385; Tabu 0; total 6,426.
- **R(3,5,5,5) ≥ 1,626** (v24: 1,596; survey: 1,430): cyclic atom (3,5,5,5 ; 1625), obtained by adding a colour of limit 3 to the atom (5,5,5 ; 473). Certificate `records/R_3_5_5_5_n1625_firstrow.txt`, checked with `tools/verify` (every vertex) and `tools/verify_linear0`. The other headline values are unchanged.
- Other examples: R(3,3,5,9) ≥ 1,552 (v24: 1,461); R(3,5,5,10) ≥ 6,205 (5,841); R(3,3,3,5,7) ≥ 3,068 (2,894); R(4,6,8,10) ≥ 32,117 (30,449).
- **Theorem-certified atoms:** 150 atoms (3,220 to 49,924 vertices) are not checked by direct search; 455 Atlas rows and 2 rows of the 11–15 sheet depend on them. The largest atom checked by direct search now has 8,855 vertices. The atom (7,8,9 ; 6580), theorem-certified in v23, has since been verified by direct search.
- `README.md`: new section "Current status" with the current headline values and their certificates. All first-row certificates listed there were re-run with the verifiers of `tools/`.
- Still pending: certificates for R(5,5,5,5,5) ≥ 46,298 and R7(5) ≥ 4,537,050. The septupling has not been compared with the literature.

## v24 — 2026-11-30
- **Correction of two published values used as seeds**, notified by their author, F. Rowley (private communication, 30 November 2026): R(8,8,8) ≥ 6,534 (the survey, rev. 18, and the Atlas up to v23 had 7,174) and R(3,10,10) ≥ 2,481 (the survey has 2,841, a transcription error). The whole Atlas was recomputed with the corrected seeds: one other row depended on them, R(3,3,3,3,10,10) ≥ 90,977 (was 91,305 by Robertson's formula; now template (9,9,3 ; 1282) × pentagon, then two quadruplings, published bricks only). These three rows are below their v22 values; every other row is that of v23 (3,304 rows above v22). No value changes in the 3-colour 11–15 sheet.
- 6,534 is also the value our neighbourhood-construction computation gave for R(8,8,8) (the "open question on R3(8)" of the note). Our planner's own constructions for the two corrected parameters are lower: R(8,8,8) ≥ 5,657 and R(3,10,10) ≥ 2,391.
- Origin counts after v24: Published 75; Published (deduced) 151; Published bricks + theorems 1,778; Our bricks + published 4,039; Our bricks 383; Tabu 0; total 6,426.
- `library/Atelier_Ramsey.cpp`: the two records of its comparison table are corrected. `atlas/Upper_bounds_2-7_colours.csv`: lower bound and gap of the three rows updated (upper bounds unchanged).
- Fixes to the v23 files: `atlas/Summary.csv` had no numbers in v23 (it was written before the workbook was recalculated); in the 3-colour 11–15 sheet the v22 label "Our bricks (Paley-doubling atoms, Nov 2026)" (133 rows) is now written "Our bricks", as in the main sheet.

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
