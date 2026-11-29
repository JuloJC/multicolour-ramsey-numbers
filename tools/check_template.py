#!/usr/bin/env python3
"""Checks the two conditions that define a Rowley template (k_1,...,k_p,3 ; m) (standard library only).

A template is a period U[1..q], q = m-1, of digits 0..p-1 and the joker J, with U[q] = J. The conditions checked here are:
  (1) the joker colour has no triangle: there are no a, b, c in the joker positions with a + b = c <= q (a = b allowed);
  (2) no colour c = 0..p-1 contains a clique K_{k_c} in the PERIODIC colouring (the colour of the length d is U[((d-1) mod q) + 1]).
      Consecutive vertices of a clique can be moved so that all consecutive gaps lie in 1..q-1 (the length q is a joker), so it is enough to look at the
      first (k-1)(q-1) = (k-1)(m-2) + 1 vertices, and, by translation, at cliques through vertex 0.
These are the hypotheses under which Rowley's composition theorem (F. Rowley, 2021) applies: composing such a template with any base gives a valid colouring.
Usage: python3 check_template.py FILE k1,k2,...,kp          FILE as in ingredients/ (comment lines start with '#', then phi, then the period with J)
"""
import sys

def has_clique(adj, cand, need):
    if need == 0: return True
    if bin(cand).count("1") < need: return False
    while cand:
        low = cand & -cand; v = low.bit_length() - 1; cand ^= low
        if bin(cand).count("1") < need - 1: return False
        if has_clique(adj, cand & adj[v], need - 1): return True
    return False

def main():
    lines = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
    phi, U = int(lines[0]), lines[1]; ks = [int(x) for x in sys.argv[2].split(",")]; q = len(U); p = len(ks)
    ok = True
    if U[q - 1] != "J": print("FAILURE: the last digit must be J"); ok = False
    J = [d for d in range(1, q + 1) if U[d - 1] == "J"]; Jset = set(J)
    tri = [(a, b) for a in J for b in J if a + b <= q and (a + b) in Jset]
    print("template (%s,3 ; m=%d): period %d, %d jokers, phi = %d" % (",".join(map(str, ks)), q + 1, q, len(J), phi))
    print("  (1) joker triangle-free (no a+b=c<=%d): %s" % (q, "yes" if not tri else "NO, e.g. %s" % (tri[0],)))
    ok = ok and not tri
    okphi = (not any(U[i] == "J" for i in range(phi))) and U[phi] == "J"           # phi = number of lengths before the first joker
    print("  (phi) phi = number of lengths before the first joker: %s" % ("yes" if okphi else "NO")); ok = ok and okphi
    for c in range(p):
        W = (ks[c] - 1) * (q - 1) + 1                             # number of vertices examined
        row = [U[((d - 1) % q)] for d in range(1, W)]
        adj = [0] * W
        for i in range(W):
            m = 0
            for j in range(W):
                if i != j and row[abs(i - j) - 1] == str(c): m |= 1 << j
            adj[i] = m
        higher = adj[0] >> 1 << 1
        found = has_clique(adj, higher, ks[c] - 1)
        print("  (2) colour %d: no K_%d in the periodic colouring (%d vertices examined, cliques through vertex 0): %s" % (c, ks[c], W, "yes" if not found else "NO"))
        ok = ok and not found
    print("TEMPLATE VALID" if ok else "TEMPLATE INVALID"); sys.exit(0 if ok else 1)
main()
