#!/usr/bin/env python3
"""Checks the hypotheses of the Shifted Composition Theorem (theory/theorem_shifted_composition.md) on a shifted template with two triangle-free added colours,
and verifies by exhaustive clique search that its compositions with several bases have the limits the theorem predicts. Standard library only.
Usage: python3 check_shifted_theorem.py [path/to/Atome_Modele.txt]     (default: ../library/Atome_Modele.txt)"""
import sys, os
LIB = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "library", "Atome_Modele.txt")

def load():
    D, A = [], {}
    for l in open(LIB, encoding="utf-8"):
        p = l.split()
        if p and p[0] == "DECALE": D.append((int(p[1]), int(p[2]), int(p[3]), int(p[4]), p[5]))
        if len(p) == 3 and p[0] == "ATOME": A.setdefault(p[1], []).append(p[2])
    return D, A

def cell(S, q, t, typ, u):                       # ('N', i) added colour i, or ('P', shift)
    ch = S[3 * q + u - 1] if typ == "T" else S[{"F": 0, "M": q, "L": 2 * q}[typ] + u - 1]
    if ch in "01": return ("N", int(ch))
    return ("P", {"J": 0, "2": -1, "3": 1}[ch])

def typ(al, p): return "T" if al == p + 1 else ("F" if al == 1 else ("L" if al == p else "M"))

def theta(p):                                    # realisable triples of row types
    th = {0: set(), 1: set()}
    for e in (0, 1):
        for a in range(1, p + 2):                  # rows 1..p, and the tail (row p+1)
            for b in range(1, p + 2):
                g = a + b - 1 + e
                if g <= p + 1: th[e].add((typ(a, p), typ(b, p), typ(g, p)))
    return th

def compose(S, q, t, V):                         # first row of the composed graph; added colours 0,1; base colours 2,3,...
    p = len(V); out = []
    for al in range(1, p + 1):
        for u in range(1, q + 1):
            c = cell(S, q, t, typ(al, p) if al != p + 1 else "T", u)
            out.append(str(c[1]) if c[0] == "N" else str(2 + int(V[al + c[1] - 1])))
    for u in range(1, t + 1):
        c = cell(S, q, t, "T", u); out.append(str(c[1]) if c[0] == "N" else str(2 + int(V[p + 1 + c[1] - 1])))
    return "".join(out)

def hypotheses(S, q, t):
    ref = theta(30); nR = vR = nT = vT = 0
    for e in (0, 1):
        for (t1, t2, t3) in ref[e]:
            for u in range(1, (t if t1 == "T" else q) + 1):
                for v in range(1, (t if t2 == "T" else q) + 1):
                    if (1 if u + v > q else 0) != e: continue
                    w = u + v - e * q
                    if w < 1 or (t3 == "T" and w > t) or w > q: continue
                    c = [cell(S, q, t, t1, u), cell(S, q, t, t2, v), cell(S, q, t, t3, w)]; nT += 1
                    if all(x[0] == "P" for x in c):
                        nR += 1; vR += (c[2][1] != c[0][1] + c[1][1] + 1 - e)
                    if c[0][0] == c[1][0] == c[2][0] == "N" and c[0] == c[1] == c[2]: vT += 1
    return nR, vR, nT, vT

def has_clique(adj, cand, need):
    if need == 0: return True
    if bin(cand).count("1") < need: return False
    while cand:
        low = cand & -cand; v = low.bit_length() - 1; cand ^= low
        if bin(cand).count("1") < need - 1: return False
        if has_clique(adj, cand & adj[v], need - 1): return True
    return False

def valid(row, ks):                              # linear colouring: cliques through vertex 0 suffice (translation argument)
    n = len(row) + 1
    for c, k in enumerate(ks):
        adj = [0] * n
        for i in range(n):
            m = 0
            for j in range(n):
                if i != j and row[abs(i - j) - 1] == str(c): m |= 1 << j
            adj[i] = m
        if has_clique(adj, adj[0] >> 1 << 1, k - 1): return False
    return True

D, A = load()
ref = theta(30)
print("Row-type triples: Theta_p is contained in Theta_30 for p = 3..15 (equal from p = 5):",
      all(all(theta(p)[e] <= ref[e] for e in (0, 1)) for p in range(3, 16)))
for kA, kB, q, t, S in D:
    if (kA, kB) != (3, 3): continue
    nR, vR, nT, vT = hypotheses(S, q, t)
    print("Shifted template (3,3 ; q=%d, t=%d): Rule R: %d triples of special cells, %d violations; Rule T: %d triples of cells, %d monochromatic added-colour triangles" % (q, t, nR, vR, nT, vT))
    for nom, V, lim in [("K2 (one length)", "0", [3]), ("C5, atom (3,3 ; 5)", A["3,3"][0], [3, 3]), ("Paley, atom (4,4 ; 17)", A["4,4"][0], [4, 4]), ("atom (3,3,7 ; 81)", max(A["3,3,7"], key=len), [3, 3, 7])]:
        row = compose(S, q, t, V); ks = [3, 3] + lim
        print("   base %-24s: composed graph of %4d vertices, limits %s: %s" % (nom, len(row) + 1, tuple(ks), "valid (no forbidden clique)" if valid(row, ks) else "FAILURE"))
