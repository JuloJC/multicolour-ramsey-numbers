#!/usr/bin/env python3
"""Search for colourings of K_N invariant under multiplication by i on the ring of Gaussian integers Z[i]/(m), m = a + bi, N = a^2 + b^2.
The colour of the edge {x, y} depends only on x - y, is the same for g and -g, and is unchanged by g -> i*g (and optionally by complex conjugation).
Variables of the SAT problem are the orbits of difference classes; forbidden cliques (through 0, the graph is vertex-transitive) are added lazily.
Requires the Python package python-sat (pip install python-sat). Usage:
    python3 gaussian_ring_search.py 3,5,5 146 60        # limits, N, seconds per attempt; tries every m = a + bi of norm N
Colours 0, 1, ... follow the increasing order of the limits. On success the colouring (one colour per element of the ring) is written to a text file;
check the result with verify.cpp (see the repository README): for a cyclic ring the colouring is a circulant, i.e. the first row is the list of the colours of the elements 1, ..., N-1."""
import sys, time, math, itertools
from pysat.solvers import Cadical153

def cliques_cayley(G,col,c,k,cap):
    """cliques de taille k contenant 0 dans le graphe de couleur c : retourne des ensembles de classes de differences"""
    N=G.N; S=[g for g in range(1,N) if col[g]==c]; n=len(S)
    if n<k-1: return []
    adj=[0]*n
    for i in range(n):
        m=0
        for j in range(n):
            if i!=j and col[G.dif[S[i]][S[j]]]==c: m|=1<<j
        adj[i]=m
    out=[]
    def rec(cand,need,path):
        if len(out)>=cap: return
        if need==0: out.append(list(path)); return
        if bin(cand).count("1")<need: return
        while cand and len(out)<cap:
            low=cand&-cand; v=low.bit_length()-1; cand^=low
            if bin(cand).count("1")<need-1: return
            path.append(v); rec(cand&adj[v],need-1,path); path.pop()
    rec((1<<n)-1,k-1,[])
    res=[]
    for cl in out:
        pts=[0]+[S[i] for i in cl]; cs=set()
        for a in range(len(pts)):
            for b in range(a+1,len(pts)): cs.add(G.classe(G.dif[pts[a]][pts[b]]))
        res.append(cs)
    return res

class GZ:
    """anneau Z[i]/(m), m = a + b i : groupe additif (r,t), r<g, t<w, avec N = g*w = a^2+b^2, g = pgcd(a,b)"""
    def __init__(self,a,b):
        self.a=a;self.b=b;self.N=a*a+b*b;g=math.gcd(a,b);self.g=g;self.w=self.N//g
        # base HNF : (g, s) et (0, w) ; s tel que (g,s) = combinaison entiere de (a,b) et (-b,a)
        # on cherche u,v avec u*a - v*b = g  ->  (g, u*b + v*a)
        def egcd(x,y):
            if y==0: return (x,1,0)
            d,s,t=egcd(y,x%y); return (d,t,s-(x//y)*t)
        d,u,v=egcd(a,b); v=-v if False else v
        # u*a + v*b = d  : combinaison u*(a,b) + (-v)*(-b,a) = (u*a + v*b, u*b - v*a) = (d, u*b - v*a)
        self.s=(u*b - v*a)%self.w if self.w else 0
        self.d=d
        N=self.N; self.elt=[(r,t) for r in range(g) for t in range(self.w)]; self.idx={e:i for i,e in enumerate(self.elt)}
        self.dif=[[0]*N for _ in range(N)]
        for x in range(N):
            for y in range(N):
                self.dif[x][y]=self.norm(self.elt[x][0]-self.elt[y][0],self.elt[x][1]-self.elt[y][1])
        self.neg=[self.norm(-e[0],-e[1]) for e in self.elt]
        self.cls={};self.reps=[]
        for gg in range(1,N):
            r=min(gg,self.neg[gg])
            if r not in self.cls: self.cls[r]=len(self.reps); self.reps.append(r)
    def norm(self,x,y):
        g=self.g; q=x//g; r=x-q*g; y=y-q*self.s; return self.idx[(r,y%self.w)]
    def classe(self,gg): return self.cls[min(gg,self.neg[gg])]
    def mul(self,p,q):
        """multiplication par p + q i : (x,y) -> (p x - q y, q x + p y)"""
        return [self.norm(p*e[0]-q*e[1],q*e[0]+p*e[1]) for e in self.elt]
def orbites(G,mults):
    seen={};orbs=[]
    for gg in range(1,G.N):
        c=G.classe(gg)
        if c in seen: continue
        orb={c};pile=[gg]
        while pile:
            x=pile.pop()
            for m in mults:
                y=m[x]; cy=G.classe(y)
                if cy not in orb: orb.add(cy); pile.append(y)
        idx=len(orbs);orbs.append(orb)
        for k in orb: seen[k]=idx
    return orbs,seen
def cherche(G,Ks,mults,tmax):
    orbs,seen=orbites(G,mults);no=len(orbs);r=len(Ks);var=lambda o,c:o*r+c+1;S=Cadical153()
    for o in range(no):
        S.add_clause([var(o,c) for c in range(r)])
        for a in range(r):
            for b in range(a+1,r): S.add_clause([-var(o,a),-var(o,b)])
    t0=time.time();it=0
    while time.time()-t0<tmax:
        it+=1
        if not S.solve(): return None,it,no
        m=set(l for l in S.get_model() if l>0);ocol=[[c for c in range(r) if var(o,c) in m][0] for o in range(no)]
        col=[0]+[ocol[seen[G.classe(gg)]] for gg in range(1,G.N)];bad=0
        for c in range(r):
            for cs in cliques_cayley(G,col,c,Ks[c],100): S.add_clause(list({-var(seen[k],c) for k in cs})); bad+=1
        if bad==0: return col,it,no
    return 'TEMPS',it,no
def modules(N):
    res=[]
    for a in range(0,int(N**0.5)+1):
        b2=N-a*a; b=int(round(b2**0.5))
        if b*b==b2 and a>=b: res.append((a,b))
    return res

if __name__ == "__main__":
    Ks = tuple(sorted(int(x) for x in sys.argv[1].split(","))); N = int(sys.argv[2]); tmax = float(sys.argv[3])
    for a, b in modules(N):
        G = GZ(a, b); rot = G.mul(0, 1); conj = [G.norm(e[0], -e[1]) for e in G.elt]
        for nom, mults in (("rotation by i", [rot]), ("rotation by i and conjugation", [rot, conj])):
            t = time.time(); col, it, no = cherche(G, Ks, mults, tmax)
            print("(%s) Z[i]/(%d+%di), N=%d, group Z_%d x Z_%d, %s, %d orbits: %s (%.0f s)" % (sys.argv[1], a, b, N, G.g, G.w, nom, no, "FOUND" if isinstance(col, list) else ("no verdict" if col == "TEMPS" else "impossible"), time.time() - t), flush=True)
            if isinstance(col, list):
                open("gaussian_%s_N%d_%d_%d.txt" % (sys.argv[1].replace(",", ""), N, a, b), "w").write(" ".join(map(str, col)) + "\n"); break
