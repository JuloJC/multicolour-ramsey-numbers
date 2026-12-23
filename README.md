# Nine new lower bounds for multicolour classical Ramsey numbers, and an Atlas of lower bounds

Julien Courties, November 2026.

**Abstract.** We give explicit edge colourings (or, for the two largest, explicit recipes) that improve the best lower bounds known to us for nine multicolour classical Ramsey numbers, and we publish an *Atlas* of lower bounds for 6,426 parameter sets R(k<sub>1</sub>,…,k<sub>r</sub>) (2 to 7 colours, limits up to 10) together with a three-colour extension up to limits 15. Seven of the nine colourings are verified exhaustively by programs that are independent of the programs that found them. The constructions combine F. Rowley's template-and-atom composition, the quadrupling of Xu, Xie, Exoo and Radziszowski, circulant colourings found by SAT, and two non-linear colourings (one found by tabu search, one by SAT search on a ring of Gaussian integers), and one circulant atom found by the same Gaussian-integer search. The nine bounds have since been raised: the current values are in the next section.

## Current status: Atlas v26 (23 December 2026)

The table of Section 1 records the nine bounds as they were first published here (versions 13 to 15). Since then the library of atoms has grown from 74 to 1,881 atoms, and most of these bounds have been raised. The current values are those of the Atlas ([`Atlas_bornes_Ramsey_multicolore_EN_v26.xlsx`](Atlas_bornes_Ramsey_multicolore_EN_v26.xlsx), [`ATLAS_v26.md`](ATLAS_v26.md), [`Atlas_Ramsey_v26.pdf`](Atlas_Ramsey_v26.pdf)); the history is in [`CHANGELOG.md`](CHANGELOG.md).

| Number | Current bound (v26) | Certificate (first row of a cyclic colouring) | Checked with |
| --- | --- | --- | --- |
| R(3,5,5) | **≥ 147** | [`R_3_5_5_n146_firstrow.txt`](records/R_3_5_5_n146_firstrow.txt) | `verify`, `verify_linear0` |
| R(3,5,6) | **≥ 197** | [`R_3_5_6_n196_firstrow.txt`](records/R_3_5_6_n196_firstrow.txt) | `verify`, `verify_linear0` |
| R(3,5,7) | **≥ 277** | [`R_3_5_7_n276_firstrow.txt`](records/R_3_5_7_n276_firstrow.txt) | `verify`, `verify_linear0` |
| R(4,4,5) | **≥ 159** | [`R_4_4_5_n158_firstrow.txt`](records/R_4_4_5_n158_firstrow.txt) | `verify`, `verify_linear0` |
| R(4,5,5) | **≥ 268** | [`R_4_5_5_n267_firstrow.txt`](records/R_4_5_5_n267_firstrow.txt) | `verify`, `verify_linear0` |
| R(4,4,6) | **≥ 204** | [`R_4_4_6_n203_firstrow.txt`](records/R_4_4_6_n203_firstrow.txt) | `verify`, `verify_linear0` |
| R(3,4,8) | **≥ 195** | [`R_3_4_8_n194_firstrow.txt`](records/R_3_4_8_n194_firstrow.txt) | `verify`, `verify_linear0` |
| R(3,4,9) | **≥ 252** | [`R_3_4_9_n251_firstrow.txt`](records/R_3_4_9_n251_firstrow.txt) | `verify`, `verify_linear0` |
| R(5,5,5) | **≥ 474** | [`R_5_5_5_n473_firstrow.txt`](records/R_5_5_5_n473_firstrow.txt) | `verify`, `verify_linear0` |
| R(6,6,6) | **≥ 1,133** | [`R_6_6_6_n1132_firstrow.txt`](records/R_6_6_6_n1132_firstrow.txt) | `verify`, `verify_linear0` |
| R(3,4,5,5) | **≥ 930** | [`R_3_4_5_5_n929_firstrow.txt`](records/R_3_4_5_5_n929_firstrow.txt) | `verify`, `verify_linear0` |
| R(3,4,5,6) | **≥ 1,316** | [`R_3_4_5_6_n1315_firstrow.txt`](records/R_3_4_5_6_n1315_firstrow.txt) | `verify`, `verify_linear0` |
| R(3,5,5,5) | **≥ 1,626** | [`R_3_5_5_5_n1625_firstrow.txt`](records/R_3_5_5_5_n1625_firstrow.txt) | `verify`, `verify_linear0` |
| R(5,5,5,5) | **≥ 4,313** | [`R_5_5_5_5_n4312_firstrow.txt`](records/R_5_5_5_5_n4312_firstrow.txt) | `verify_linear0` (cliques through vertex 0) |
| R(3,10,10) | **≥ 2,607** | [`R_3_10_10_n2606_firstrow.txt`](records/R_3_10_10_n2606_firstrow.txt) | `verify_linear0` (cliques through vertex 0) |
| R(4,4,4,4) | **≥ 696** | [`R_4_4_4_4_n695_firstrow.txt`](records/R_4_4_4_4_n695_firstrow.txt) | `verify`, `verify_linear0` |
| R(5,5,5,5,5) | **≥ 46,298** | not yet in this repository | – |
| R<sub>7</sub>(5) | **≥ 4,537,050** | not yet in this repository | – |

`verify` examines every vertex; `verify_linear0` examines the cliques through vertex 0, which is enough for a linear colouring (Section 4). The last two bounds, and many rows of the Atlas, rest on atoms that were not checked by direct search: they are cyclic quadruplings or septuplings of library atoms, valid by lemmas formalised in Lean 4 ([`theory/Quadruplement.lean`](theory/Quadruplement.lean), [`theory/Septuplement.lean`](theory/Septuplement.lean)) whose hypotheses are checked by program. Such atoms are marked "theorem-certified" in the Atlas. We have not searched the literature for an earlier statement of the septupling, and the comparison with published values is limited to the survey (rev. 18) and the sources cited in the Atlas.

## 1. The nine bounds as first published here (versions 13 to 15)

R(k<sub>1</sub>,…,k<sub>r</sub>) is the least N such that every r-colouring of the edges of K<sub>N</sub> contains, for some i, a monochromatic K<sub>k<sub>i</sub></sub> in colour i. A colouring of K<sub>N</sub> in which colour i contains no K<sub>k<sub>i</sub></sub> for every i proves R(k<sub>1</sub>,…,k<sub>r</sub>) ≥ N + 1.

**The first column of bounds below is not current.** This table records the nine bounds as they were first published in this repository in early November 2026, with the certificates of that time, which are kept. The column "Current bound (v26)" repeats the value of the table above.

| Number | Bound when first published | Current bound (v26) | Order N of the first colouring | Previous best known to us at that time | Certificate of the first bound | Verified |
| --- | --- | --- | --- | --- | --- | --- |
| R(3,5,5) | ≥ 147 | **≥ 147** (unchanged) | 146 | 139 (published, Radziszowski rev. 18, Table XIb) | [`R_3_5_5_n146_firstrow.txt`](records/R_3_5_5_n146_firstrow.txt) | exhaustive |
| R(3,5,6) | ≥ 192 | **≥ 197** | 191 | 181 (published, Table XIb) | [`R_3_5_6_n191_firstrow.txt`](records/R_3_5_6_n191_firstrow.txt) | exhaustive |
| R(3,5,7) | ≥ 267 | **≥ 277** | 266 | 241 (published, Table XIb) | [`R_3_5_7_n266_firstrow.txt`](records/R_3_5_7_n266_firstrow.txt) | exhaustive |
| R(4,4,5) | ≥ 154 | **≥ 159** | 153 | 149 (computed by Rowley's composition from published bricks; no value published for these parameters; 128 by monotonicity) | [`R_4_4_5_n153_matrix.txt`](records/R_4_4_5_n153_matrix.txt) (matrix) | exhaustive |
| R(4,5,5) | ≥ 241 | **≥ 268** | 240 | 217 (deduced from published values by quadrupling; no value published for these exact parameters) | [`R_4_5_5_n240_matrix.txt`](records/R_4_5_5_n240_matrix.txt) (matrix) | exhaustive |
| R(3,4,5,5) | ≥ 770 | **≥ 930** | 769 | 729 (Rowley 2022, arXiv:2203.13476; survey) | [`R_3_4_5_5_n769_firstrow.txt`](records/R_3_4_5_5_n769_firstrow.txt) | exhaustive |
| R(3,4,5,6) | ≥ 1,065 | **≥ 1,316** | 1,064 | 865 (deduced from published values by quadrupling; no value published for these exact parameters) | [`R_3_4_5_6_n1064_matrix.txt`](records/R_3_4_5_6_n1064_matrix.txt) (matrix) | exhaustive |
| R(5,5,5,5,5) | ≥ 44,338 | **≥ 46,298** | 44,337 | 41,626 (survey Table XIa; Rowley 2022) | [`R_5_5_5_5_5_n44337_firstrow.txt`](records/R_5_5_5_5_5_n44337_firstrow.txt) | exhaustive (vertex 0) |
| R<sub>7</sub>(5) = R(5,5,5,5,5,5,5) | ≥ 4,344,970 | **≥ 4,537,050** | 4,344,969 | 3,974,441 (Rowley 2022, Table 2) | [`R_5_5_5_5_5_5_5_n4344969_firstrow.txt`](records/R_5_5_5_5_5_5_5_n4344969_firstrow.txt) | composition theorem (see §4) |

"Exhaustive" means that the clique search was run on the whole colouring by the verifiers of this repository. "Previous best known to us" is the best value in the tables we used; our search of the literature was not exhaustive (see §6).

## 2. Conventions

Colours are numbered 0,…,r−1 in increasing order of their limits (for R(3,4,5,6): colour 0 has no K<sub>3</sub>, colour 1 no K<sub>4</sub>, colour 2 no K<sub>5</sub>, colour 3 no K<sub>6</sub>).
A **linear** colouring on the vertices 0,…,N−1 gives the edge {i,j} the colour that depends only on |i−j|; it is stored as its **first row**: N−1 digits, the digit at position d being the colour of the length d. A **non-linear** colouring is stored as its full **matrix** (N lines of N digits, 0 on the diagonal).

## 3. Methods

This section and the next describe how the nine colourings of Section 1 (the first certificates) were built and verified. The colourings behind the current values are cyclic atoms of the library ([`library/Atome_Modele.txt`](library/Atome_Modele.txt)), found by doubling or by adding a colour to a cyclic atom, or built by cyclic quadrupling and septupling; the construction of every row is in the Calculation column of the Atlas.

**Composition (Rowley).** A *template* is a period of m−1 digits in which 0,1,… are colours of the template and `J` is a *joker*, a triangle-free length reserved for a colour of the base; φ is the number of lengths before the first joker. Composing a template with a linear colouring V on n vertices (the *base* or *atom*) gives a linear colouring on N = (m−1)(n−1) + 1 + φ vertices: for μ = 1,…,n−1 write the period once, each joker being replaced by the colour of the length μ of V, then append the first φ digits of the period. The limits of the result are those of the template followed by those of V (F. Rowley, *A generalised linear Ramsey graph construction*, Australasian J. Combin., 2021; arXiv:2203.13476, 2022). [`tools/compose.py`](tools/compose.py) is our re-implementation; [`tools/build_all.py`](tools/build_all.py) rebuilds six of the certificates from their ingredients in [`ingredients/`](ingredients/) and checks that they are identical to the stored files.

| First bound | Template | Base | Origin of the ingredients |
| --- | --- | --- | --- |
| R(3,5,5) | – | circulant atom (3,5,5 ; 146) | found by SAT search on the Gaussian-integer ring Z[i]/(11+5i) (see below) |
| R(3,5,6) | (5,6,3 ; 136) | K<sub>2</sub> | template found by our SAT searches |
| R(3,5,7) | (5,7,3 ; 188) | K<sub>2</sub> | template found by our SAT searches |
| R(3,4,5,5) | (5,3 ; 10) | circulant atom (3,4,5 ; 86) | template from Rowley's tables; atom found by our SAT search |
| R(3,4,5,6) | (3,3,5,3 ; 112) × K<sub>3</sub> → linear block (3,4,3,5 ; 266), then one quadrupling | – | template found by our SAT searches |
| R(5,5,5,5,5) | (5,5,3 ; 99) | atom (5,5,5 ; 453) | atom: Exoo, R<sub>3</sub>(5) ≥ 454 (published) |
| R<sub>7</sub>(5) | (5,5,3 ; 99) | the colouring of R(5,5,5,5,5) | – |

**Quadrupling.** Four copies of a base colouring are glued as in Xu, Xie, Exoo and Radziszowski, *Constructive lower bounds on classical multicolor Ramsey numbers*, Electron. J. Combin. 11 (2004) #R35; the rule is written out in [`tools/build_matrix_R3456.py`](tools/build_matrix_R3456.py), which rebuilds the 1064 × 1064 matrix of R(3,4,5,6) from the 266-vertex block [`ingredients/base_3_4_3_5_n266_firstrow.txt`](ingredients/base_3_4_3_5_n266_firstrow.txt).

**Gaussian-integer rings.** The ring Z[i]/(m) of Gaussian integers modulo m = a + bi has N = a² + b² elements, and multiplication by i is a rotation of order 4 of its additive group. We search colourings of K<sub>N</sub> in which the colour of the edge {x, y} depends only on x − y, and is unchanged by multiplication by i (the classes of differences are merged into orbits, which leaves about N/4 variables for a SAT solver with lazy generation of forbidden cliques). For m = 11 + 5i the group is cyclic of order 146, so the colouring is a circulant, hence a linear atom: this is the (3,5,5 ; 146) colouring. For m = 12 + 3i the group is Z<sub>3</sub> × Z<sub>51</sub>, not cyclic, which gives the non-linear (4,4,5 ; 153) colouring. [`tools/search/gaussian_ring_search.py`](tools/search/gaussian_ring_search.py) reproduces the search (it needs the Python package python-sat); `verify.cpp` checks the results independently.

**Tabu search.** The 240-vertex colouring for R(4,5,5) is non-linear: it was found by a tabu search that starts from a linear colouring and minimises the number of monochromatic forbidden cliques.

**Templates and atoms found by SAT.** Circulant atoms are found by a counterexample-guided SAT search: the solver colours the N/2 distinct distances and an exact clique search returns violated constraints. Templates are searched with the same engine under the template conditions.

## 4. Verification

All verifiers use only the standard library of Python or C++ and are independent of the programs that produced the colourings. Compile with `g++ -O2 -o verify tools/verify.cpp` and `g++ -O2 -o verify_linear0 tools/verify_linear0.cpp`.

```bash
# exhaustive, EVERY vertex examined (no symmetry argument); current bounds
./verify firstrow records/R_3_4_5_5_n929_firstrow.txt 3,4,5,5      # SUCCESS ... R(3,4,5,5) >= 930   (about 10 s)
./verify firstrow records/R_3_4_5_6_n1315_firstrow.txt 3,4,5,6     # SUCCESS ... R(3,4,5,6) >= 1316  (about 12 s)
./verify firstrow records/R_3_5_5_5_n1625_firstrow.txt 3,5,5,5     # SUCCESS ... R(3,5,5,5) >= 1626  (about 20 s)

# the same verifier on the first certificates of Section 1
./verify firstrow records/R_3_5_5_n146_firstrow.txt 3,5,5          # SUCCESS ... R(3,5,5) >= 147
./verify firstrow records/R_3_5_6_n191_firstrow.txt 3,5,6          # SUCCESS ... R(3,5,6) >= 192
./verify firstrow records/R_3_5_7_n266_firstrow.txt 3,5,7          # SUCCESS ... R(3,5,7) >= 267
./verify matrix   records/R_4_5_5_n240_matrix.txt   4,5,5          # SUCCESS ... R(4,5,5) >= 241
./verify matrix   records/R_4_4_5_n153_matrix.txt   4,4,5          # SUCCESS ... R(4,4,5) >= 154
./verify firstrow records/R_3_4_5_5_n769_firstrow.txt 3,4,5,5      # SUCCESS ... R(3,4,5,5) >= 770   (about 30 s)
./verify matrix   records/R_3_4_5_6_n1064_matrix.txt 3,4,5,6       # SUCCESS ... R(3,4,5,6) >= 1065  (about 10 s)

# linear colourings: cliques through vertex 0 only (see the translation argument below); much faster, needed for large N
./verify_linear0 records/R_5_5_5_5_5_n44337_firstrow.txt 5,5,5,5,5   # R(5,5,5,5,5) >= 44338 (first bound)

python3 tools/verify.py firstrow records/R_3_4_5_5_n769_firstrow.txt 3,4,5,5   # the same check in Python (vertex 0 only), a few seconds
python3 tools/build_all.py                                                       # rebuilds six certificates from their ingredients
python3 tools/check_template.py ingredients/template_5_5_3_m99.txt 5,5            # TEMPLATE VALID (joker triangle-free; no K_5 in the periodic colouring)
```

*Translation argument.* In a linear colouring the colour of {i,j} depends only on |i−j|, so a monochromatic clique with smallest vertex x can be translated by −x into {0,…,N−1}. Hence a monochromatic clique exists if and only if one exists through vertex 0, and it suffices to search the neighbourhood of vertex 0.

**Status of the two largest colourings of Section 1 (first bounds).**

* **First bound R(5,5,5,5,5) ≥ 44,338 (N = 44,337).** Verified exhaustively with `verify_linear0` (cliques through vertex 0, by the translation argument): no K<sub>5</sub> in any of the five colours (degrees of vertex 0: 14,484 in colour 0 and 4,636 in colour 4; total running time 1,361 s on one core of our machine).
* **First bound R<sub>7</sub>(5) ≥ 4,344,970 (N = 4,344,969).** The colouring is the composition of the template (5,5,3 ; 99) with the 44,337-vertex colouring above. It has 4.3 million vertices and **cannot be verified by exhaustive search**: it rests on Rowley's composition theorem. We checked with [`tools/check_template.py`](tools/check_template.py) that the template (5,5,3 ; 99) satisfies the two defining conditions of a Rowley template as we implement them (the joker colour has no triangle, and no colour contains a forbidden clique in the periodic colouring, examined on a window of (k−1)(m−2)+1 vertices); we did not re-prove the composition theorem itself, and we have not compared our statement of the conditions line by line with Rowley's paper. The evidence we have is that (i) its composition with K<sub>2</sub> (R(3,5,5), 139 vertices), (ii) its composition with the atom (5,5,5 ; 453) (R(5,5,5,5,5), 44,337 vertices) and (iii) the same double composition as for R<sub>7</sub>(5) but starting from K<sub>2</sub> (limits (5,5,5,5,3), 13,565 vertices) were all verified exhaustively. Treat this record as conditional on the composition theorem until an independent check of the template is available.

## 5. The Atlas

[`atlas/`](atlas/) contains the Atlas of lower bounds for multicolour Ramsey numbers R(k<sub>1</sub>,…,k<sub>r</sub>): one row per parameter set (3 ≤ k<sub>1</sub> ≤ … ≤ k<sub>r</sub> ≤ 10, 2 to 7 colours, 6,426 rows), the best bound we know, its origin (published, deduced from published values, built from published bricks, built with one of our bricks, tabu), the construction, and the published material used. Files: the workbook `Atlas_bornes_Ramsey_multicolore_EN_v26.xlsx`; the same data as CSV (`Atlas_up_to_10_colours_2-7.csv`, `Atlas_3_colours_limits_11-15.csv`, `Our_records.csv`, `Summary.csv`); [`library/Atome_Modele.txt`](library/Atome_Modele.txt) lists the vector of every atom, template and shifted template used (1,881 atoms); [`bricks/bricks_vectors.txt`](bricks/bricks_vectors.txt) keeps the bricks of the first versions.

Version 26 (23 December 2026) adds 1,190 atoms to the library (1,881 atoms): 2,043 rows rise over version 25, and 3,994 of the 6,426 rows are now above their version-22 values. Rows that now exceed a value published for exactly the same parameters: R(3,10,10) >= 2,607 (published: 2,481), R(4,4,4,4) >= 696 (published: 634), R(4,4,4,4,4,4,4) >= 175,710 (published: 160,024). Raised further: R(6,6,6) >= 1,133 (v25: 1,130; published: 1,106), R(5,5,5,5) >= 4,313 (v25: 4,253; published: 4,073), R(6,6,6,6,6) >= 264,756 (v25: 264,054; published: 258,506). The theorem-based deductions are now applied on the three-colour 11-15 sheet too. See CHANGELOG.md and NOTES_v26.txt.

Version 25 (30 November 2026) adds 94 atoms to the library (691 atoms): 531 rows rise over version 24, for example R(3,5,5,5) >= 1,626, and 3,457 of the 6,426 rows are now above their version-22 values. See CHANGELOG.md and NOTES_v25.txt. Version 24 (30 November 2026) corrects two published values used as seeds, as notified by their author F. Rowley: R(8,8,8) >= 6,534 (not 7,174) and R(3,10,10) >= 2,481 (not 2,841); one other row depended on them, R(3,3,3,3,10,10) >= 90,977 (was 91,305). See CHANGELOG.md and NOTES_v24.txt. Version 23 (29 November 2026): 3,304 of the 6,426 rows improve; the library grows to 597 atoms (97 certified by the Lean theorems in `theory/`); R(5,5,5,5,5) >= 46,298 and R7(5) >= 4,537,050 (certificates to come), R(3,4,5,5) >= 930, R(3,5,6) >= 197, R(3,5,7) >= 277, R(4,5,5) >= 268, R(3,4,5,6) >= 1,316, R(4,4,5) >= 159. See CHANGELOG.md and NOTES_v23.txt. Version 21 adds the template (4,9) of width 157 (previous 151; campaign of Modeles_r_couleurs, rebuilt and verified), improving 8 rows, e.g. R(4,9,9,9) ≥ 87,585, R(4,4,4,4,9) ≥ 19,725, R(4,9,9,9,9,9) ≥ 112,195,581; a template (5,9) of width 300 was also found but the library's 313 is wider. Version 20 adds a template (4,9) of width 151 (previous 149) found by the symmetric-template search, improving 3 rows: R(4,4,4,4,9) ≥ 19,095, R(3,4,4,4,4,10) ≥ 76,377, R(4,4,4,4,6,6,9) ≥ 4,467,864. Version 19 adds a new circulant atom (6,7; 104) found by the cooperative circulant search (previous atom 102; the published two-colour construction is 114, so this is not a two-colour record), which improves 5 Atlas rows: R(6,6,6,7) ≥ 24,204, R(6,7,7,7) ≥ 48,716, R(6,6,6,6,6,7) ≥ 5,663,370, R(6,6,6,7,7,7) ≥ 11,399,345, R(6,7,7,7,7,7) ≥ 22,944,497. Version 18 extends the divisibility argument to cliques of every size (counting the K_m of one colour in a hypothetical critical colouring with nested regular neighbourhoods); 6,079 upper bounds decrease, by small amounts (for example R(3,6,8) ≤ 5,931 instead of 5,932), without changing any known bound. Version 17 adds a sheet of **upper bounds** for all 6,426 rows (`atlas/Upper_bounds_2-7_colours.csv`, computed by `tools/upper_bounds.py`): seeds from the survey's two-colour tables (Ia, Ib, IIa), R(3,3,3) = 17, R(3,3,4) = 30 and R(3,3,3,3) ≤ 61 (Tatarević 2026, preprint), then the Greenwood–Gleason recursion with its parity refinement and the divisibility-by-3 argument of Boza (2026) as we reconstruct it; the engine reproduces the published R(3,3,5) ≤ 57, R(3,4,4) ≤ 77, R(4,4,4) ≤ 229, R(3,4,5) ≤ 157, R(3,3,6) ≤ 91. Only 11 rows are exact values; for more than three colours the gap is enormous. Version 16 of the Atlas adds the circulant atom (3,4,6 ; 113) (one row improves: R(3,3,3,4,6) ≥ 1,124). Version 15 of the Atlas adds the (3,5,5 ; 146) atom (52 rows improve, for example R(3,3,5,5) ≥ 438 and R(3,5,5,5,5) ≥ 14,252) and the (4,4,5 ; 153) colouring. Version 14 of the Atlas integrates the S-templates of widths 111 and 380 of Ageron et al. (arXiv:2112.03175), converted into Ramsey templates (checked with `tools/check_template.py`): 29 rows with at least four triangle-free colours improve, for example R(3,3,3,3,3,3,4) ≥ 3,153 and R(3,3,3,3,9,9) ≥ 62,316. These rows use published templates, not ours.

An Atlas row labelled "Our bricks" or "Our bricks + published" is a candidate bound, not a claimed record: for most parameter sets no value is published. Only the rows of the tables above, and those of the Our records tab of the workbook, are presented as improvements, and only relative to the tables we used. The published values were copied by hand from Radziszowski's survey (rev. 18) and from Rowley's tables: a copying error is possible and should be checked before any citation. Exhaustive search checks only the atoms of the library, up to 23,702 vertices; the 326 theorem-certified atoms are not checked by direct search, and the other Atlas rows rely on the composition, quadrupling and septupling theorems.

## 6. Prior art and limits

* Our literature search was not exhaustive: it covered Radziszowski's *Small Ramsey Numbers* (DS1, rev. 18), Rowley's papers (arXiv:1912.01164, 2107.03560, 2203.13476), Xu–Xie–Exoo–Radziszowski (2004), Exoo–Tatarevic (2015) and a few 2026 preprints. If an earlier or better result exists, please open an issue and we will credit it and correct this file.
* The templates (5,5,3 ; 99), (5,6,3 ; 136), (5,7,3 ; 188) and (3,3,5,3 ; 112) were found by our searches; we compared (4,5,3) and (5,5,3) with Rowley's tables only.
* The atoms of this repository (the circulant (3,4,5 ; 86) and others) have sizes below or equal to published bounds for their own parameters; they are ingredients, not claims.
* These are computer-verified lower bounds on the order of explicit colourings, or colourings obtained from verified ingredients by published theorems. They have **not been peer reviewed**.

## 7. Repository layout

| Path | Content |
| --- | --- |
| `records/` | the certificates (first rows or matrices) of the nine records |
| `ingredients/` | the templates (`J` = joker, φ on the first line), atoms and the 266-vertex block used by the constructions |
| `tools/` | `verify.cpp`, `verify.py`, `verify_linear0.cpp`, `compose.py`, `build_all.py`, `check_template.py`, `build_matrix_R3456.py` |
| `atlas/` | the Atlas (xlsx and CSV) |
| `bricks/` | vectors of all bricks used by the Atlas |
| `theory/` | a composition theorem for shifted templates with triangle-free added colours, with its proof and a checking script ([`theory/theorem_shifted_composition.md`](theory/theorem_shifted_composition.md)), and the underlying lemma ([`theory/lemma_shifted_templates.md`](theory/lemma_shifted_templates.md)); candidate results, not peer reviewed |
| `library/` | the Atelier Ramsey (C++ source) and the library of bricks as a text file: everything needed to reproduce and update the Atlas ([`library/README.md`](library/README.md)) |
| `CHANGELOG.md` | history of versions: new bricks, improved Atlas rows, corrections |
| `results.json`, `SHA256SUMS`, `LICENSE` | the claims in machine-readable form; checksums (`sha256sum -c SHA256SUMS`); MIT for code, CC0 for data |

## References

* S. Radziszowski, *Small Ramsey Numbers*, Electron. J. Combin., Dynamic Survey DS1, rev. 18 (2026).
* F. Rowley, *Improved lower bounds for multicolour Ramsey numbers using SAT-solvers*, arXiv:2203.13476 (2022); *A generalised linear Ramsey graph construction*, Australasian J. Combin. (2021).
* X. Xu, Z. Xie, G. Exoo, S. Radziszowski, *Constructive lower bounds on classical multicolor Ramsey numbers*, Electron. J. Combin. 11(1) (2004) #R35.
* G. Exoo, M. Tatarevic, *New lower bounds for 28 classical Ramsey numbers*, Electron. J. Combin. 22(3) (2015) #P3.11.

## Acknowledgements

The search and verification programs were developed with the assistance of Claude (Anthropic). The author is responsible for the contents of this repository.

## Citation

J. Courties, *Eight new lower bounds for multicolour classical Ramsey numbers, and an Atlas of lower bounds*, GitHub repository, 2026.
