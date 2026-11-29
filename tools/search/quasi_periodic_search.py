#!/usr/bin/env python3
"""Quasi-periodic search for circulant atoms: the colour of the length d (1 <= d <= N/2) is read from the cell of the torus [0,1)^2 that contains the point
(alpha*d + phi1, beta*d + phi2) mod 1, the torus being cut into G x G cells (G = 3..8); alpha, beta, phi1, phi2 are drawn at random. A SAT solver (python-sat) chooses the colour of
each cell, with lazy generation of forbidden cliques. Usage:   python3 quasi_periodic_search.py 3,4,6 113 120      (limits, N, seconds). The atom, if found, is written to a file
(first row: the colours of the lengths 1, ..., N-1) and can be checked with verify.cpp / verify.py (see README)."""
import sys, time, random
from pysat.solvers import Cadical153

def cliques_circ(S,N,k,cap=200):
    """cliques de taille k dans le graphe circulant de longueurs S (ensemble de longueurs repliees), contenant le sommet 0 ; renvoie les ensembles de longueurs repliees"""
    P=sorted(d for d in range(1,N) if min(d,N-d) in S); idx={d:i for i,d in enumerate(P)}; n=len(P)
    adj=[0]*n
    for i,a in enumerate(P):
        for j in range(i+1,n):
            if min(P[j]-a,N-(P[j]-a)) in S: adj[i]|=1<<j; adj[j]|=1<<i
    res=[]
    def rec(R,cand):
        if len(res)>=cap: return
        if len(R)==k-1: res.append(tuple(R)); return
        if len(R)+bin(cand).count('1')<k-1: return
        while cand:
            v=(cand&-cand).bit_length()-1; cand&=cand-1
            rec(R+[v],cand&adj[v] & ~((1<<(v+1))-1))
            if len(res)>=cap: return
    rec([],(1<<n)-1)
    out=[]
    for R in res:
        vs=[0]+[P[i] for i in R]
        out.append(frozenset(min((vs[j]-vs[i])%N,(N-(vs[j]-vs[i]))%N) for i in range(len(vs)) for j in range(i+1,len(vs))))
    return out
def resout(N,Ks,groupe_de,ng,tmax=2.0):
    """groupe_de[d] (d=1..H) : groupe de la longueur d ; SAT sur les ng groupes avec cliques paresseuses"""
    H=N//2; r=len(Ks); var=lambda g,c:g*r+c+1; S=Cadical153()
    for g in range(ng):
        S.add_clause([var(g,c) for c in range(r)])
        for a in range(r):
            for b in range(a+1,r): S.add_clause([-var(g,a),-var(g,b)])
    t0=time.time()
    while time.time()-t0<tmax:
        if not S.solve(): return None
        m=set(x for x in S.get_model() if x>0); gc=[[c for c in range(r) if var(g,c) in m][0] for g in range(ng)]
        col={d:gc[groupe_de[d]] for d in range(1,H+1)}; bad=0
        for c in range(r):
            cls={d for d in range(1,H+1) if col[d]==c}
            for cl in cliques_circ(cls,N,Ks[c],60): S.add_clause(list({-var(groupe_de[d],c) for d in cl})); bad+=1
        if bad==0: return col
    return None
def groupes_quasi(N,G,al,be,ph1,ph2):
    H=N//2; ids={};gd={}
    for d in range(1,H+1):
        cell=(int(G*((al*d+ph1)%1.0)),int(G*((be*d+ph2)%1.0)))
        if cell not in ids: ids[cell]=len(ids)
        gd[d]=ids[cell]
    return gd,len(ids)
def groupes_aleatoires(N,ng):
    H=N//2; gd={d:random.randrange(ng) for d in range(1,H+1)}; used=sorted(set(gd.values())); mp={g:i for i,g in enumerate(used)}
    return {d:mp[g] for d,g in gd.items()},len(used)
def groupes_quasi(N,G,al,be,ph1,ph2):
    H=N//2; ids={};gd={}
    for d in range(1,H+1):
        cell=(int(G*((al*d+ph1)%1.0)),int(G*((be*d+ph2)%1.0)))
        if cell not in ids: ids[cell]=len(ids)
        gd[d]=ids[cell]
    return gd,len(ids)

if __name__ == "__main__":
    Ks = tuple(int(x) for x in sys.argv[1].split(",")); N = int(sys.argv[2]); tmax = float(sys.argv[3]); random.seed(7)
    t0 = time.time(); essais = 0
    while time.time() - t0 < tmax:
        G = random.choice([3, 4, 5, 6, 7, 8]); gd, ng = groupes_quasi(N, G, random.random(), random.random(), random.random(), random.random()); essais += 1
        col = resout(N, Ks, gd, ng, 1.0)
        if col:
            seq = "".join(str(col[min(d, N - d)]) for d in range(1, N)); open("atom_%s_N%d_quasi.txt" % (sys.argv[1].replace(",", ""), N), "w").write(seq + "\n")
            print("FOUND after %d draws (%d groups, %.0f s)" % (essais, ng, time.time() - t0)); break
    else: print("nothing in %d draws" % essais)
