"""Separate replay: tan(b), affine cross products, unbounded tail, direct volume,
and a different outward rounding. No imports from the first verifier.
"""
from pathlib import Path
from itertools import combinations,product
from math import isqrt,prod
from fractions import Fraction as R
from collections import Counter
root=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("Run without -O")
strips=[(4770,4980,5176,5435),(4980,5200,5100,5663),(5200,5420,4715,5892),(5420,5660,4315,6142),(5660,5820,4070,6309),(5820,5950,3880,6445)]
def cs(t):
    z=R(t,10000)
    return (1-z*z)/(1+z*z),2*z/(1+z*z)
def inner(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def normal(a,b):
    x,y,z=a[:3]
    u,v,w=b[:3]
    return y*w-v*z,z*u-w*x,x*v-y*u
def multiply(t,v):return tuple(t*i for i in v)
def add(a,b):return tuple(u+v for u,v in zip(a,b))
def lin(d,T):
    return tuple(sum(ui*dj for ui,dj in zip(row,d)) for row in zip(*T))
def rounded_sqrt(y):
    p=10**10
    k=isqrt(int(y*(p*p)))+1
    assert (k-1)**2<=p*p*y<k*k
    return R(k,p)
def reduce_row(v,c,d):
    a=(*v,c,d)
    g=prod(t.denominator for t in a)
    return tuple(int(g*t) for t in a)
def tangent(rows,T,log):
    # t >= T, x = n/cos b, row[0:3].x <= row[3] + t*row[4]
    log['systems']+=1
    for a,b,c in combinations(rows,3):
        M=normal(b,c),normal(c,a),normal(a,b)
        q=inner(a,M[0])
        if not q:continue
        p=lin((a[3],b[3],c[3]),M)
        v=lin((a[4],b[4],c[4]),M)
        if q<0:q,p,v=-q,multiply(-1,p),multiply(-1,v)
        l,r=T,None
        for h in rows:
            k=h[4]*q-inner(h,v)
            m=inner(h,p)-h[3]*q
            if k>0:l=max(l,R(m,k))
            if k<0:r=R(m,k) if r is None else min(r,R(m,k))
            if k==0 and m>0:break
            if r is not None and l>r:break
        else:
            log['edges']+=1
            # Test direct vector norms, and a stationary point of error if necessary.
            A=inner(v,v)-q*q
            B=inner(p,v)
            ts=[l]
            if r is None:
                log['rays']+=1
                assert A<0 or (not A and B<=0)
            else:ts.append(r)
            if A<0 and -A*l<=B and (r is None or B<=-A*r):
                ts.append(R(B,-A))
                log['maxima']+=1
            for t in ts:
                i,j=t.numerator,t.denominator
                y=add(multiply(i,v),multiply(j,p))
                assert inner(y,y)<q*q*(i*i+j*j)
def positive(v):
    # Every plane through a pair of rays has the remaining two strictly on opposite sides.
    for i,j in combinations(range(4),2):
        n=normal(v[i],v[j])
        assert prod(inner(n,v[k]) for k in range(4) if k not in (i,j))<0
def verify(L,H,D,E,points,extras,stats):
    g,w=cs(L)
    a,b=cs(H)
    rows=[reduce_row(p,rounded_sqrt(inner(p,p)),0) for p in points]
    for d in [D,E]:
        c,s=cs(d)
        eq=rows+[reduce_row((-c,0,z),-a,b) for z in [-s,s]]
        for P in extras:
            more=[]
            if P:
                X,adj=P
                W=add(X,multiply(-1,adj))
                assert inner(X,adj)==1 and inner(adj,adj)==1
                more=[reduce_row(multiply(-1,X),-1,rounded_sqrt(inner(W,W)))]
            tangent(eq+more,w/g,stats)
def split(path):
    i=int(path[0])
    assert path[1] in ['a','b']
    f=path[1]
    l,h,d,e=strips[i]
    rect=[(l,h),(d,e),(0,1024),(0,1024)]
    for ch in path[2:]:
        m=int(ch)//2
        begin,end=rect[m]
        mid=(begin+end)//2
        rect[m]=(begin,mid) if int(ch)%2==0 else (mid,end)
    assert all(a<b for a,b in rect)
    return i,f,rect
def surface():
    log=Counter()
    pieces={(i,f):[] for i in range(6) for f in "ab"}
    for line in (root/'faces.txt').read_text(encoding='ascii').splitlines():
        key,*raw=line.split()
        i,f,rect=split(key)
        pieces[i,f].append(rect)
        (L,H),(d,e),xx,yy=rect
        aux=[]
        for u,v in product(xx,yy):
            x=R(-5,3)+R(10,3)*R(u,1024)
            y=(5+3*x)/4
            z=(5-3*x)/4
            if f=='a':
                z*=R(v,1024)
                P=(-R(3,5),R(4,5),0)
            else:
                y*=R(v,1024)
                P=(R(3,5),0,R(4,5))
            aux.append(((x,y,z),P))
        if not raw:
            assert all(inner(X,X)*cs(L)[0]**2<1 for X,P in aux)
            log['empty']+=1
            continue
        assert len(raw)==12
        rays=[tuple(map(int,raw[k:k+3])) for k in range(0,12,3)]
        positive(rays)
        verify(L,H,d,e,rays,aux,log)
        log['valid']+=1
    for (i,f),parts in pieces.items():
        l,h,d,e=strips[i]
        assert sum(prod(b-a for a,b in q) for q in parts)==(h-l)*(e-d)*1024**2
        for x,y in combinations(parts,2):
            assert any(b<=c or a>=d for (a,b),(c,d) in zip(x,y))
    print("faces, multiplicities retained",log)
def base():
    log=Counter()
    boxes=[]
    for line in (root/'direct.txt').read_text(encoding='ascii').splitlines():
        *row,kind=line.split()
        l,h,d,e,p,q=map(int,row)
        assert kind in ('T','E') and 0<p<10000 and 0<q<10000
        c,s=cs(p)
        a,b=cs(q)
        V=[(-a,b,0),(-a,-b,0)]+([(c,s,0),(c,-s,0)] if kind=='E' else [(c,0,s),(c,0,-s)])
        if kind=='T':positive(V)
        verify(l,h,d,e,V,[None],log)
        boxes.append((l,h,d,e))
    # Check all open cells by exact midpoint, closures cover all edges.
    for L,H,D,E in [(4142,4770,5176,8391),(5950,7072,2480,10000)]+[(l,h,e,10000) for l,h,d,e in strips]:
        x=sorted({L,H}|{t for row in boxes for t in row[:2] if L<t<H})
        y=sorted({D,E}|{t for row in boxes for t in row[2:] if D<t<E})
        for u,v in zip(x,x[1:]):
            for g,h in zip(y,y[1:]):
                assert any(2*a<=u+v<=2*b and 2*c<=g+h<=2*d for a,b,c,d in boxes)
    print('direct',log)
if __name__=='__main__':
    base()
    surface()
    print('PASS')

