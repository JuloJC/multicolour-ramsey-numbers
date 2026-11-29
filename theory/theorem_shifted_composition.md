# A composition theorem for shifted templates with triangle-free added colours

Julien Courties, November 2026. **Status: candidate theorem with a complete proof and a computer check of its hypotheses; not peer reviewed; priority not checked against the literature** (see "Prior art").

## Setting

A *base* is a linear colouring V of the vertices 0,…,p (p ≥ 3 lengths 1,…,p). Its colours are the *base colours* j = 1,…,s; v(λ) is the colour of the length λ, and ω_j(V) is the largest size of a clique of colour j in V.

A *shifted template* of *width* q and *tail* t (0 ≤ t < q) is a table of labels, one for each row type τ ∈ {F, M, L} and position u ∈ {1,…,q}, and one for each tail position u ∈ {1,…,t}. A label is either an *added colour* A_i (i = 1,…,r) or a *special cell* P_a with shift a ∈ {−1, 0, 1}. To keep base indices in range, special cells with a = −1 are not allowed in F rows, with a = +1 not in L rows, and in the tail only a = −1 is allowed.

The *composed graph* W has N = pq + t + 1 vertices 0,…,N−1 and is linear. Every length d ∈ {1,…,N−1} is written d = (α − 1)q + u with 1 ≤ α ≤ p + 1 and 1 ≤ u ≤ q (α = p + 1 only in the tail, u ≤ t). Row α has type F if α = 1, L if α = p, T if α = p + 1, M otherwise. The edge of length d has the added colour i if its label is A_i, and the base colour v(α + a) if its label is P_a.

A *realisable triple* is a choice of e ∈ {0,1}, rows α, β ∈ {1,…,p+1}, γ = α + β − 1 + e ≤ p + 1, and positions u, v, w with u + v = w + e·q, w ∈ {1,…,q} (positions in the tail are ≤ t), together with the three labels c(α,u), c(β,v), c(γ,w). These are exactly the triples of labels met by three vertices x < y < z, by the computation below.

* **Rule R.** If the three labels of a realisable triple are special with shifts a, b, c, then c = a + b + 1 − e.
* **Rule T.** No realisable triple has the same added colour A_i three times.

## Theorem

*Let the template satisfy Rules R and T for the given p ≥ 3. Then W contains no triangle in any added colour, and for every base colour j the largest clique of colour j in W has at most ω_j(V) vertices.*

**Corollary.** If V has limits (l_1,…,l_s) on p + 1 vertices (that is, ω_j(V) < l_j), then W has limits (3,…,3, l_1,…,l_s) (r threes) on pq + t + 1 vertices, so R(3,…,3, l_1,…,l_s) ≥ pq + t + 2.

## Proof

**Step 0, additivity with carry.** Let x < y < z be vertices of W and write y − x = (α_1 − 1)q + u_1, z − y = (α_2 − 1)q + u_2, z − x = (α_3 − 1)q + u_3. Since z − x = (y − x) + (z − y), u_1 + u_2 − u_3 = (α_3 − α_1 − α_2 + 1)·q. The left side lies between 2 − q and 2q − 1, so it is 0 or q: put e = (u_1 + u_2 − u_3)/q ∈ {0,1}; then α_3 = α_1 + α_2 − 1 + e. Hence (α_1, α_2, α_3, u_1, u_2, u_3) is a realisable triple (the indices are in range because z − x ≤ N − 1; when α_3 = p + 1, u_3 ≤ t).

**Step 1, added colours.** If x, y, z were a triangle of colour A_i, the three labels of the realisable triple of Step 0 would all be A_i, contradicting Rule T.

**Step 2, base colours.** Let x_1 < … < x_s be a clique of base colour j. For a < b write x_b − x_a = (α_ab − 1)q + u_ab; its label is a special cell P_{a_ab}; put λ_ab = α_ab + a_ab, which lies in {1,…,p} by the restrictions on shifts, and v(λ_ab) = j. For a < b < c, Step 0 gives e with α_ac = α_ab + α_bc − 1 + e, and the three labels are special, so Rule R gives a_ac = a_ab + a_bc + 1 − e. Therefore λ_ac = α_ac + a_ac = (α_ab + α_bc − 1 + e) + (a_ab + a_bc + 1 − e) = λ_ab + λ_bc. Define y_1 = 0 and y_b = λ_{1b} (b ≥ 2). The identity applied to (1, a, b) gives λ_ab = y_b − y_a for 1 < a < b. All λ are ≥ 1 and ≤ p, so 0 = y_1 < y_2 < … < y_s ≤ p, and the edge {y_a, y_b} of V has length λ_ab, hence colour j. So {y_1,…,y_s} is a clique of colour j in V, and s ≤ ω_j(V). ∎

## Remarks

1. **Unshifted case.** If all special cells have shift 0, Rule R says that no realisable triple of special cells has e = 0: the special colour is triangle-free. Rule T is then Rowley's condition on the added colours (no triangle in the periodic colouring). For r = 3 added colours and no shifts, the Schur templates of Ageron et al. satisfy both rules.
2. **Only the row types matter.** A realisable triple depends on (α, β, γ) only through the row types. The set of realisable type triples for a given p is contained in the set for p = 30 for every 3 ≤ p ≤ 15, and equal from p = 5 on (checked by computer; the theorem itself is stated for the actual p, so nothing depends on this remark). Rules R and T therefore need to be checked only once on a finite table of about q² · |types| triples.
3. **What the theorem does not cover.** Added colours with a limit k ≥ 4 (for instance the template (3,4 ; q = 19) of our library): a K_k in an added colour is not decided by triples. The theorem covers the template (3,3 ; q = 10, t = 2).

## Computer check

[`check_shifted_theorem.py`](check_shifted_theorem.py) (standard library only) checks the hypotheses on the template (3,3 ; q = 10, t = 2): Rule R holds on 87 triples of special cells, Rule T on 762 triples, with no violation. It then composes the template with four bases and searches exhaustively for forbidden cliques: K₂ (13 vertices), the 5-cycle colouring (3,3 ; 5) (43 vertices), the Paley colouring (4,4 ; 17) (163 vertices) and our atom (3,3,7 ; 81) (803 vertices, which gives R(3,3,3,3,7) ≥ 804). All four compositions have exactly the limits predicted by the theorem. An earlier run on the base (3,3,3,3 ; 45) (443 vertices) also passed.

## Prior art

Rowley (2021) states the unshifted construction; Bengone et al. (arXiv:2607.15034, 2026) introduce shifted templates for Schur numbers (sum-free partitions), with an admissibility rule equivalent to Rules R and T for triangle-free colours. The Theorem is the translation of their construction to linear Ramsey graphs, with arbitrary base colours handled by Step 2. We have not found this statement in the literature, but our search was not exhaustive and it may be known or an easy consequence of known results. Please tell us of any earlier reference.
