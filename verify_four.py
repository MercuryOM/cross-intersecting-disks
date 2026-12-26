"""Exact finite part of the four-point proof. Standard Python 3, no floats or dependencies.
Input: faces.txt (tree leaves with optional four integer rays), direct.txt (old E/T rows).
"""
from math import isqrt
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import hashlib
if not __debug__:raise SystemExit("assertions required")
base=Path(__file__).resolve().parent
K=10000
H=1024
zones=[
 (4770,4980,5176,5435),
 (4980,5200,5100,5663),
 (5200,5420,4715,5892),
 (5420,5660,4315,6142),
 (5660,5820,4070,6309),
 (5820,5950,3880,6445)]
def load(name):
    raw=(base/name).read_bytes()
    print(name,'SHA256',hashlib.sha256(raw).hexdigest())
    return [line.split() for line in raw.decode('ascii').splitlines()]
def trig(i):
    assert 0<=i<=K
    return K*K-i*i,2*i*K,K*K+i*i
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm(a):return dot(a,a)
def det(a,b,c):
    x,y,z=a
    u,v,w=b
    i,j,k=c
    return x*(v*k-w*j)+y*(w*i-u*k)+z*(u*j-v*i)
def cramer(A,b):
    return tuple(det(*(row[:j]+(t,)+row[j+1:] for row,t in zip(A,b))) for j in range(3))
def tetra(V):
    assert len(V)==4
    signs=[(-1)**i*det(*(V[:i]+V[i+1:])) for i in range(4)]
    assert min(signs)>0 or max(signs)<0
def poly(rows,l,stats):
    # Every row is (a, b, c) with a.Y <= b+c*s, s=cot(radius).
    co,si,_=trig(l)
    assert 0<l<K
    stats['systems']+=1
    for triple in combinations(rows,3):
        A,p,q=zip(*triple)
        D=det(*A)
        if not D:continue
        # Y(s) = (P+sQ)/D
        P,Q=cramer(A,p),cramer(A,q)
        if D<0:
            P,Q,D=tuple(-x for x in P),tuple(-x for x in Q),-D
        lo,hi=F(0),F(co,si)
        for a,b,c in rows:
            g,h=dot(a,Q)-D*c,D*b-dot(a,P)
            if g>0:hi=min(hi,F(h,g))
            if g<0:lo=max(lo,F(h,g))
            if (g==0 and h<0) or lo>hi:break
        else:
            stats['intervals']+=1
            # unscaled squared error polynomial A2*s^2+2*A1*s+A0
            A2,A1,A0=norm(Q)-D*D,dot(P,Q),norm(P)-D*D
            tests={lo,hi}
            if A2<0 and lo<=F(-A1,A2)<=hi:
                stats['turns']+=1
                tests.add(F(-A1,A2))
            for t in tests:
                n,k=t.numerator,t.denominator
                delta=-(A2*n*n+2*A1*n*k+A0*k*k)
                assert delta>0, (triple,lo,hi,t,delta)
                den=D*D*(k*k+n*n)
                val=delta*10**9//den
                stats['min_ppb']=min(stats.get('min_ppb',10**9),val)
def system(l,r,d,sites,X=None):
    # If X is supplied the integer triple represents X/(6H^2).
    # Site lengths are rounded up; this only enlarges the set of potential misses.
    assert 0<l<=r<K and 0<d<=K
    c,s,k=trig(d)
    p,q,h=trig(r)
    rows=[(v,0,isqrt(norm(v)-1)+1) for v in sites]
    rows.extend([((-c*h,0,j*s*h),q*k,-p*k) for j in (-1,1)])
    if X is not None:
        M=6*H*H
        R=norm(X)-M*M
        assert R>=0
        # Rational upper bound on |X-P|, with P the common incident unit site.
        B=10**6
        rows.append((tuple(-u*B for u in X),isqrt(R*B*B)+1,-M*B))
    return rows
def corner(f,t,k):
    # x=(5/3)(2t/H-1); y=(5/2)(t/H); z=(5/2)(1-t/H).
    # Exactly one of y,z gets the extra factor k/H.
    assert f in (0,1) and 0<=t<=H and 0<=k<=H
    return (10*(2*t-H)*H,15*t*(k if f else H),15*(H-t)*(H if f else k))
def verify_leaf(f,box,ray,stats):
    l,r,d,e,u,v,g,h=box
    Xs={corner(f,t,k) for t,k in product((u,v),(g,h))}
    if not ray:
        c,s,j=trig(l)
        assert max(norm(X) for X in Xs)*c*c < (6*H*H*j)**2
        stats['excluded']+=1
        return
    assert len(ray)==12
    sites=[tuple(ray[i:i+3]) for i in range(0,12,3)]
    tetra(sites)
    stats['layouts']+=1
    for m,X in product((d,e),Xs):
        poly(system(l,r,m,sites,X),l,stats)
def tree(tag,f,box,leaves,stats):
    if tag in leaves:
        try:verify_leaf(f,box,leaves.pop(tag),stats)
        except AssertionError:
            print("FAIL at",tag,box)
            raise
        return
    keys=[key for key in leaves if key.startswith(tag)]
    assert keys,('uncovered',tag)
    split=int(keys[0][len(tag)])//2
    assert 0<=split<4
    j=2*split
    mid=(box[j]+box[j+1])//2
    assert box[j]<mid<box[j+1]
    for side in (0,1):
        b=box.copy()
        b[j+1-side]=mid
        tree(tag+str(j+side),f,b,leaves,stats)
def faces():
    stats=Counter()
    leaves={}
    for key,*ray in load('faces.txt'):
        assert key not in leaves
        leaves[key]=list(map(int,ray))
    end=4770
    for i,(l,r,d,e) in enumerate(zones):
        assert end==l<r and 0<d<e<K
        end=r
        # selection lemma gives D>=d throughout the strip
        c,s,h=trig(d)
        p,q,k=trig(r)
        assert 3*c*c>=h*h and c*c*k*k>=(q*q-p*p)*h*h
        for f in (0,1):
            tree(str(i)+'ab'[f],f,[l,r,d,e,0,H,0,H],leaves,stats)
    assert end==5950 and not leaves
    print('additional support',dict(stats))
def direct():
    stats=Counter()
    boxes=[]
    for *nums,kind in load('direct.txt'):
        l,r,d,e,P,Q=map(int,nums)
        assert kind in ('E','T') and 0<P<K and 0<Q<K and 0<d<=e<=K
        a,b,h=trig(P)
        c,s,k=trig(Q)
        # Exact E coplanar trapezoid or T tetrahedron, positive and negative x.
        sites=[(a,j*b,0) if kind=='E' else (a,0,j*b) for j in (-1,1)]+[(-c,j*s,0) for j in (-1,1)]
        if kind=='T':tetra(sites)
        for m in (d,e):poly(system(l,r,m,sites),l,stats)
        stats[kind]+=1
        boxes.append((l,r,d,e))
    for L,R,U,V in [(4142,4770,5176,8391),(5950,7072,2480,K)]+[(l,r,e,K) for l,r,d,e in zones]:
        knots=sorted({L,R}|{i for z in boxes for i in z[:2] if L<i<R})
        for x,y in zip(knots,knots[1:]):
            top=U
            for a,b in sorted((m,n) for l,r,m,n in boxes if l<=x<y<=r):
                if a<=top:top=max(top,b)
            assert top>=V
    print('direct',dict(stats))
def constants():
    assert 14142**2<2*K*K # tan(22.5 degrees) > 4142/K
    assert 2*7072**2>K*K # tan(a*/2)<7072/K
    assert (2*K*K-5176**2)**2>3*K**4 # D(d0)>5176
    c,s,h=trig(2480)
    assert 9*c*c>7*h*h
    # Machin and alternating Taylor bounds on the remaining threshold overlaps
    def atanpartial(n,m):
        return sum(F((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(m+1))
    pi_hi=16*atanpartial(5,8)-4*atanpartial(239,3)
    assert pi_hi<F(31415927,10**7)
    from math import factorial
    for deg,code in [(F(51,2),4770),(F(40),8391)]:
        x=pi_hi*deg/180
        sin_hi=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(7))
        cos_lo=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(8))
        assert 0<sin_hi*K<cos_lo*code
    # The high-d hand argument is used up to 52 degrees, since 4770 > K*tan(25.5 deg).
    pi_lo=16*atanpartial(5,9)-4*atanpartial(239,4)
    x=pi_lo*26/180
    assert x>0 and x+x**3/3>F(4770,K) # tan x >= x+x^3/3
    assert pi_hi/18<F(7,40) and pi_hi*24/180<F(42,100)
    assert 1-F(7,40)**2/2>F(98,100)
    assert F(84,100)+F(7,40)*F(42,100)/F(90,100)<F(98,100)
    assert F(7,40)/F(98,100)**2<F(32,100)<F(1,3)-F(7,40)**2/162
    print("thresholds passed; 51 < angle(4770) < 52")
if __name__=='__main__':
    constants()
    direct()
    faces()
    print('PASS')

