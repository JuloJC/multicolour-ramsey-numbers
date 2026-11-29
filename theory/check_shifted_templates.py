import sys, itertools
"""Checks Rule R of a shifted template (see lemma_shifted_templates.md) and composes it with a base atom.
Usage: python3 check_shifted_templates.py   (reads the shifted templates of the library file Atome_Modele.txt in the current folder)"""
def lis():
    D=[];A={}
    for l in open('Atome_Modele.txt',encoding='utf-8'):
        p=l.split()
        if p and p[0]=='DECALE': D.append((int(p[1]),int(p[2]),int(p[3]),int(p[4]),p[5]))
        if len(p)==3 and p[0]=='ATOME': A.setdefault(p[1],[]).append(p[2])
    return D,A
def cellule(S,q,t,typ,u):
    """typ 'F','M','L','T' ; u 1..q (ou 1..t pour la queue) ; renvoie ('N',i) nouvelle couleur i, ou ('P',shift)"""
    if typ=='T': ch=S[3*q+u-1]
    else: ch=S[{'F':0,'M':q,'L':2*q}[typ]+u-1]
    if ch=='0': return ('N',0)
    if ch=='1': return ('N',1)
    return ('P',{'J':0,'2':-1,'3':1}[ch])
def type_alpha(alpha,p): return 'F' if alpha==1 else ('L' if alpha==p else 'M')
def compose(S,q,t,V,p_base_colors):
    p=len(V); out=[]
    for alpha in range(1,p+1):
        for u in range(1,q+1):
            c=cellule(S,q,t,type_alpha(alpha,p),u)
            if c[0]=='N': out.append(str(c[1]))
            else:
                lam=alpha+c[1]; assert 1<=lam<=p,(alpha,u,c); out.append(str(2+int(V[lam-1])))
    for u in range(1,t+1):
        c=cellule(S,q,t,'T',u)
        if c[0]=='N': out.append(str(c[1]))
        else:
            lam=p+1+c[1]; assert 1<=lam<=p,("queue",u,c); out.append(str(2+int(V[lam-1])))
    return "".join(out)
def regle_R(S,q,t):
    """verifie la regle R pour tous les triples realisables (types des lignes alpha, beta, gamma = alpha+beta-1+e, p grand)"""
    p=12; fautes=0; n=0
    typs=lambda a:type_alpha(a,p)
    for e in (0,1):
        for al in range(1,p+1):
            for be in range(1,p+1):
                ga=al+be-1+e
                for u in range(1,q+1):
                    for v in range(1,q+1):
                        if (1 if u+v>q else 0)!=e: continue
                        w=u+v-e*q
                        if ga<=p:
                            c1,c2,c3=cellule(S,q,t,typs(al),u),cellule(S,q,t,typs(be),v),cellule(S,q,t,typs(ga),w)
                        elif ga==p+1 and w<=t:
                            c1,c2,c3=cellule(S,q,t,typs(al),u),cellule(S,q,t,typs(be),v),cellule(S,q,t,'T',w)
                        else: continue
                        if c1[0]=='P' and c2[0]=='P' and c3[0]=='P':
                            n+=1
                            if c3[1]!=c1[1]+c2[1]+1-e: fautes+=1
    return n,fautes
if __name__=="__main__":
    D,A=lis()
    for kA,kB,q,t,S in D:
        n,f=regle_R(S,q,t)
        print("decale (%d,%d ; q=%d, t=%d) : %d triples de cases speciales examines, violations de la regle R : %d"%(kA,kB,q,t,n,f))
        if (kA,kB)==(3,3):
            V=max(A['3,3,7'],key=len); s=compose(S,q,t,V,3); open('composition_shifted_3_3_x_337.txt','w').write(s+"\n"); print("   composition avec l'atome (3,3,7 ; %d) : %d sommets, limites (3,3,3,3,7)"%(len(V)+1,len(s)+1))
