"""Exact checker for the two successive tetrahedron edges. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
from collections import Counter
if not __debug__: raise RuntimeError("run without -O")
def cs(n):
    w=F(n,1000)
    return (1-w*w)/(1+w*w), 2*w/(1+w*w)
def add(p,q): return tuple(a+b for a,b in zip(p,q))
def mul(p,t): return tuple(a*t for a in p)
def dot(p,q):return sum(a*b for a,b in zip(p,q))
def sq(p):return dot(p,p)
def cross(p,q):
    x,y,z=p
    a,b,c=q
    return y*c-z*b,z*a-x*c,x*b-y*a
def mix(p,q,t):return add(mul(p,1-t),mul(q,t))
def root(z,upper=True):
    assert z>=0
    K=10**10
    j=isqrt(z.numerator*K*K//z.denominator)
    return F(j+int(upper),K)
def red(p,q):
    c,s=cs(p)
    u,v=cs(q)
    L=(1/c,0,0)
    H=(-1/u,0,0)
    P=(1/c,(1+u/c)/v,0)
    Q=(-1/u,0,(1+c/u)/s)
    return (L,P),(H,Q),(P,Q)
def unit(sign,b,c):
    t=10000**2+b*b+c*c
    return F(sign*(200000000-t),t),F(20000*b,t),F(20000*c,t)
def vertices(P):
    assert len(P)==4 and all(sq(u)==1 for u in P)
    X=[]
    for i,w in enumerate(P):
        a,b,c=P[:i]+P[i+1:]
        k=dot(a,cross(b,c))
        assert k
        u=mul(add(add(cross(a,b),cross(b,c)),cross(c,a)),1/k)
        assert all(dot(u,v)==1 for v in [a,b,c]) and dot(u,w)<0
        X.append(u)
    return X
def parse(line):
    region,signs,vals=map(str.strip,line.split('|'))
    units=list(map(int,vals.split()))
    assert len(signs)==4 and len(units)==8 and set(signs)<=set('+-')
    P=[unit(1 if s=='+' else -1,*units[2*i:2*i+2]) for i,s in enumerate(signs)]
    coords=list(map(int,region.split()))
    assert len(coords) in [5,8]
    return P,coords[:2],[coords[i:i+3] for i in range(2,len(coords),3)]
from math import lcm,ceil,floor
K=10**12
def fmt(a):return '⟨'+','.join(map(str,a))+'⟩'
def enc(p):
    d=K*lcm(*(v.denominator for v in p))
    x,y,z=[int(v*d) for v in p]
    return x,y,z,d,isqrt(max(0,x*x+y*y+z*z-d*d))+1
def Q(p):return fmt(enc(p))
def T(p):
    *_,d,t=enc(p)
    return F(t,d)
def vec(ps):return '!['+','.join(map(Q,ps))+']'
def cut(p,q,depth=0):
    assert depth<22
    if p[2]*q[2]<0:
        f=p[2]/(p[2]-q[2])
        counts['zero']+=1
    else:
        N=max(sq(p),sq(q))
        if N*hi**2<=K*K:
            counts['radius']+=1
            return '.small'
        if all(dot(x,y)+T(x)*T(y)<1 for x in [p,q] for y in [U,V]):
            counts['third']+=1
            return '.extra'
        b=max(lo,*[isqrt(K*K//M) for M in [N,max(sq(U),sq(V))]])
        a=isqrt(K*K-b*b)+1
        l=(998556*b-76000*a)//1001444
        r=isqrt(max(K*K//3,K*K-2*b*b))+1
        j=isqrt(K*K-l*l)
        k=isqrt(K*K-r*r)
        e=1 if p[2]+q[2]>=0 else -1
        if all(c*x[0]-s*e*x[2]+a*T(x)<b for c,s in [(l,j),(r,k)] for x in [p,q]):
            counts['pair']+=1
            return '(.pair '+fmt([b,a,l,j,r,k,e])+')'
        f=F(1,2)
    w=mix(p,q,f)
    return f'(.cut {Q(w)} {f.numerator} {f.denominator} {cut(p,w,depth+1)} {cut(w,q,depth+1)})'
def pos(i,t):return mix(*E[i],F(t,100))
def lower(n):return floor(K*cs(n)[0])
def upper(n):return ceil(K*cs(n)[0])
def start(imports):return ''.join('import '+s+'\n' for s in imports)+'namespace G\nset_option maxHeartbeats 20000000\n'
def save(n,s):Path(n+'.lean').write_text(s+'end G\n',encoding='utf8')
lines=Path('sites.txt').read_text(encoding='utf-8-sig').splitlines()
assert lines[0].split()==['470','426','38']
E=red(470,426)
c,s=cs(470)
u,v=cs(426)
A=[(c,0,s),(c,0,-s),(-u,v,0),(-u,-v,0)]
data=start(['Edges'])+f'def trialP : FourQ := {vec(A)}\ndef trialV : FourQ := {vec(vertices(A))}\ntheorem trialOK : checks trialP trialV := by decide +kernel\n'
for n,p in zip('LHPQ',[E[0][0],E[1][0],*E[2]]):data+=f'def red{n} : Q := {Q(p)}\n'
save('Trial',data)
allrows=[]
counts=Counter()
modules=[]
for n,line in enumerate(lines[1:],1):
    P,(l,h),regions=parse(line)
    lo,hi=lower(h),upper(l)
    W=vertices(P)
    data=start(['Edges'])+f'def P{n} : FourQ := {vec(P)}\ndef V{n} : FourQ := {vec(W)}\ntheorem ok{n} : checks P{n} V{n} := by decide +kernel\n'
    for i,j,k in regions:
        U,V=pos(i,j),pos(i,k)
        name=f'block{n}_{i}'
        allrows.append((i,j,k,l,h,name))
        proof=''
        for a,b in combinations(range(4),2):
            t=cut(W[a],W[b])
            tag=f'{name}_{a}{b}'
            data+=f'def {tag} : Cert := {t}\ntheorem {tag}pass : verify {lo} {hi} {Q(U)} {Q(V)} (V{n} {a}) (V{n} {b}) {tag} = true := by decide +kernel\n'
            proof+=f'\n    (verify_ok _ {tag}pass)'
        data+=f'theorem {name} : Row {lo} {hi} {Q(U)} {Q(V)} :=\n  six ok{n}{proof}\n'
    modules.append('Blue'+str(n))
    save(modules[-1],data)
print('blue',len(modules),len(allrows),counts)
def part(i,j,k,l,h):
    cand=[(a,b,c,d,n) for m,a,b,c,d,n in allrows if m==i and a<k and j<b and c<h and l<d]
    for a,b,c,d,n in cand:
        if a==j and k==b and c<=l and h<=d:return f'(narrow {n} (by decide) (by decide))'
    for m in sorted({b for a,b,c,d,n in cand}):
        if j<m<k and all(not a<m<b for a,b,c,d,n in cand):
            return f'(rowR {Q(pos(i,m))} {m-j} {k-j} (by decide +kernel) {part(i,j,m,l,h)} {part(i,m,k,l,h)})'
    for m in sorted({d for a,b,c,d,n in cand}):
        if l<m<h:
            # an integer B cut can be either adjacent rounded threshold
            return f'(rowB {lower(m)} {part(i,j,k,m,h)} {part(i,j,k,l,m)})'
    raise ValueError(cand)
# choose consistent floors for all inner endpoints, ceiling at the global maximum
data=start(['Trial']+modules)
for i,(u,v) in enumerate(['LP','HQ','PQ']):
    data+=f'theorem strip{i} : Row {lower(601)} {upper(475)} red{u} red{v} :=\n  {part(i,0,100,475,601)}\n#print axioms strip{i}\n'
save('Strips',data)
