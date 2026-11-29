import sys, functools, itertools
sys.setrecursionlimit(100000)
# ---- germes : valeurs exactes et bornes superieures publiees (survey rev. 18, tables Ia/Ib/IIa ; Tatarevic 2026 ; Boza 2026 est retrouve par la regle de divisibilite)
SEED={}
def s(t,v,src): SEED[tuple(sorted(t))]=(v,src)
for (k,l),v in {(3,3):6,(3,4):9,(3,5):14,(3,6):18,(3,7):23,(3,8):28,(3,9):36,(4,4):18,(4,5):25}.items(): s((k,l),v,"valeur exacte [survey Ia]")
for l,v in zip(range(10,16),[41,50,59,68,77,87]): s((3,l),v,"survey Ia (k=3)")
for l,v in zip(range(16,24),[97,109,120,132,145,157,171,185]): s((3,l),v,"survey IIa (k=3)")
Ib={4:{5:25,6:40,7:58,8:79,9:105,10:135,11:170,12:210,13:256,14:307,15:364},5:{5:46,6:85,7:133,8:193,9:282,10:381,11:511,12:672,13:860,14:1081,15:1341},
    6:{6:160,7:270,8:423,9:651,10:944,11:1346,12:1855,13:2499,14:3301,15:4305},7:{7:492,8:832,9:1368,10:2119,11:3197,12:4665,13:6653,14:9260,15:12635},
    8:{8:1518,9:2662,10:4402,11:7040,12:10836},9:{9:4956,10:8675,11:14631},10:{10:16064}}
for k,row in Ib.items():
    for l,v in row.items(): s((k,l),v,"Angeltveit-McKay [survey Ib]")
s((3,3,3),17,"valeur exacte (Greenwood-Gleason 1955)"); s((3,3,4),30,"valeur exacte (Codish-Frank-Itzhakov-Miller 2016)"); s((3,3,3,3),61,"Tatarevic 2026 (arXiv:2610.36648), 62 dans le survey")
SRC={}
@functools.lru_cache(maxsize=None)
def U(t):
    t=tuple(sorted(x for x in t if x>=3))
    if len(t)==0: return 1
    if len(t)==1: return t[0]
    if t in SEED: SRC[t]=SEED[t][1]; return SEED[t][0]
    r=len(t); subs=[tuple(sorted(t[:i]+(t[i]-1,)+t[i+1:])) for i in range(r)]; Ui=[U(sb) for sb in subs]
    P=2-r+sum(Ui); best=P; how="recurrence"
    if P%2==0 and any(u%2==0 for u in Ui): best=P-1; how="recurrence + parite (Greenwood-Gleason)"
    # comptage des cliques (generalise la parite de Greenwood-Gleason, m = 2, et la divisibilite par 3 de Boza 2026, m = 3) : sur P-1 sommets tout sommet a les degres Ui-1 ; si a chaque niveau j
    # le sous-probleme t^(j) (k_i0 diminue de j) est a sa borne de recurrence U = P, le voisinage iteré de couleur i0 est regulier de taille s_j = U(t^(j)) - 1 ; le nombre de K_m de couleur i0
    # vaut (P-1) s_1 ... s_{m-1} / m! et doit etre entier, pour m = 2, ..., k_i0 - 1
    if best==P:
        import math
        for i in range(r):
            k=t[i]
            if k<4: continue
            num=P-1
            for m in range(2,k):
                if m>=3:
                    tprev=tuple(sorted(x for x in (t[:i]+(k-(m-2),)+t[i+1:]) if x>=3))      # le voisinage itere N^(m-2) doit etre critique a sa borne de recurrence pour etre regulier
                    if U(tprev)!=Pval(tprev): break
                tj=tuple(sorted(x for x in (t[:i]+(k-(m-1),)+t[i+1:]) if x>=3)); num*=U(tj)-1
                if num%math.factorial(m): best=P-1; how="recurrence + comptage des K%d de couleur %d (divisibilite par %d!)"%(m,k,m); break
            if best<P: break
    # fusion de deux couleurs (rarement utile)
    for a,b in (itertools.combinations(range(r),2) if r>=3 else []):
        m=U((t[a],t[b]))
        if m<=15:
            rest=tuple(x for i,x in enumerate(t) if i not in (a,b))+(m,); v=U(rest)
            if v<best: best=v; how="fusion de deux couleurs"
    SRC[t]=how; return best
def Pval(t):
    t=tuple(sorted(x for x in t if x>=3))
    if len(t)<=1: return U(t)
    r=len(t); return 2-r+sum(U(tuple(sorted(t[:i]+(t[i]-1,)+t[i+1:]))) for i in range(r))
if __name__=="__main__":
    tests={(3,3,5):57,(3,4,4):77,(3,4,5):157,(3,3,6):91,(4,4,4):229,(3,3,3,4):149,(3,3,3,3,3):None,(3,3,3,3,3,3,3):None,(3,3,7):None,(3,4,6):None,(3,5,5):None,(4,4,5):None}
    for t,exp in tests.items(): print("U%s = %d%s  [%s]"%(t,U(t)," (attendu %d)"%exp if exp else "",SRC.get(tuple(sorted(t)),"germe")))
