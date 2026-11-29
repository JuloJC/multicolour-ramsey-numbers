# A lemma on shifted templates for linear Ramsey graphs

Julien Courties, November 2026. **Status: candidate result, proof below, not peer reviewed; priority not checked against the literature** (see "Prior art").

## Setting

A *base* is a linear colouring V of the vertices 0,…,p (so n = p + 1 vertices, lengths 1,…,p), with colours called *base colours*; v(λ) is the colour of the length λ.
A *shifted template* of width q and tail t is a table of labels: for each row type τ ∈ {F, M, L} (first row, middle rows, last row) and each position u ∈ {1,…,q}, and for the tail positions u ∈ {1,…,t}, a label that is either an *added colour* A_i or a *special cell* P_a, with a ∈ {−1, 0, 1} (the shift). Special cells with a = −1 are not allowed in F rows, nor with a = +1 in L rows, nor with a ≥ 0 in the tail, so that base indices stay in {1,…,p}.

The *composed graph* W has N = pq + t + 1 vertices 0,…,N−1 and is linear: write a length d as d = (α − 1)q + u with 1 ≤ α ≤ p + 1 and 1 ≤ u ≤ q (α = p + 1 only in the tail, u ≤ t). The row type of α is F if α = 1, L if α = p, M otherwise (T for the tail). If the label is A_i, the edge has the added colour i; if it is P_a, the edge has the base colour v(α + a).

**Rule R.** For every e ∈ {0,1}, all rows α, β, γ with γ = α + β − 1 + e (γ ≤ p + 1), and all positions u, v, w with u + v = w + e·q: if the three cells (τ(α),u), (τ(β),v), (τ(γ),w) are special, with shifts a, b, c, then c = a + b + 1 − e.

## Lemma

*If the template satisfies Rule R, then for every base colour j, every clique of W whose edges all have colour j yields a clique of the same size in V in colour j. Hence the clique number of W in each base colour is at most that of V (and equal to it when the base is long enough).*

**Proof.** Let x_1 < … < x_s be a clique of colour j in W. For a < b write x_b − x_a = (α_ab − 1)q + u_ab. Because the edge has a base colour, its label is a special cell P_{a_ab}. Put λ_ab = α_ab + a_ab ∈ {1,…,p}, the base length whose colour is the colour of the edge, so v(λ_ab) = j.
Take a < b < c. From x_c − x_a = (x_c − x_b) + (x_b − x_a) we get u_ab + u_bc − u_ac = (α_ac − α_ab − α_bc + 1)·q; since all u lie in {1,…,q}, the left side is 0 or q, so e := (u_ab + u_bc − u_ac)/q ∈ {0,1} and α_ac = α_ab + α_bc − 1 + e. The three cells are special, so Rule R gives a_ac = a_ab + a_bc + 1 − e. Adding, λ_ac = α_ac + a_ac = (α_ab + α_bc − 1 + e) + (a_ab + a_bc + 1 − e) = λ_ab + λ_bc.
Define y_1 = 0 and y_b = λ_{1b} for b ≥ 2. Applying the identity to (1, a, b) gives λ_ab = y_b − y_a for 1 < a < b. All λ are ≥ 1, so y_1 < y_2 < … < y_s, and y_s ≤ p. The edge {y_a, y_b} of V has length λ_ab, hence colour v(λ_ab) = j. So y_1,…,y_s is a clique of size s in colour j in V. ∎

## Remarks

1. **No shifts (Rowley's templates).** If every special cell has a = 0, Rule R says that c = 0 = 0 + 0 + 1 − e, i.e. e = 1: the case e = 0 (u + v = w) is forbidden for three special cells. This is exactly the condition that the joker colour has no triangle, and the Lemma recovers the known fact (F. Rowley, 2021) that the clique numbers of the base colours are preserved.
2. **Schur numbers.** For sum-free partitions the same rule appears as the admissibility condition of the shifted S-templates of Bengone et al. (arXiv:2607.15034).
3. **What the Lemma does not cover.** The clique numbers of the *added* colours A_i must be checked separately (a finite check, as in Rowley's templates for unshifted cells). The Lemma only guarantees that the base colours are not damaged, for any base and any clique size.

## Computational check

[`check_shifted_templates.py`](check_shifted_templates.py) tests Rule R on the two shifted templates of our library, (3,3 ; q = 10, t = 2) and (3,4 ; q = 19, t = 2): 968 and 2,090 triples of special cells examined, **no violation**. The composition of the first with the 81-vertex atom (3,3,7) is a linear colouring of 803 vertices with limits (3,3,3,3,7); `verify_linear0` confirms exhaustively that no colour contains its forbidden clique, hence R(3,3,3,3,7) ≥ 804.

## Prior art

Rowley's composition theorem (2021) treats unshifted templates; Bengone et al. (2026) introduce shifted templates for Schur numbers. We have not found the statement above for general linear Ramsey graphs in these papers, but we did not search the literature exhaustively, and the Lemma may well be known or an easy consequence of known results. Please tell us of any earlier reference.
