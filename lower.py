"""Exact 19-disk witness. Integer centers and radii. No sqrt or sampling.
The arrangement idea comes from Har-Peled et al., Theorem 5.3 (Discr. Math.).
"""
from itertools import combinations,combinations_with_replacement
from pathlib import Path


if not __debug__:raise RuntimeError("assertions required")
def sign(a,b,d): # a+b sqrt(d) >=0
    assert d>=0
    if a>=0:return b>=0 or a*a>=b*b*d
    return b>0 and b*b*d>=a*a
def check(disks,verbose=True):
    n=len(disks)
    ms=set()
    slack=None
    assert min(r for x,y,r in disks)>0
    for i,((x,y,r),(u,v,q)) in enumerate(combinations(disks,2)):
        a,b=u-x,v-y
        l=a*a+b*b
        assert (r-q)**2<l<(r+q)**2, (i,(x,y,r),(u,v,q),l-(r+q)**2)
        # boundary intersections (x,y)+[t(a,b) +- sqrt(d)(-b,a)]/(2l)
        t=l+r*r-q*q
        d=4*l*r*r-t*t
        assert d>0
        delta=(r+q)**2-l
        slack=delta if slack is None else min(delta,slack)
        for e in [-1,1]:
            mask=0
            for j,(X,Y,R) in enumerate(disks):
                m=2*l*(x-X)+t*a
                k=2*l*(y-Y)+t*b
                if sign((2*l*R)**2-m*m-k*k-l*d,2*e*(m*b-k*a),d):mask|=1<<j
            assert mask.bit_count()>=2
            ms.add(mask)
    maximal=sorted(m for m in ms if not any(z!=m and m&z==m for z in ms))
    allsets=list(combinations_with_replacement(maximal,3))
    hit=max((a|b|c).bit_count() for a,b,c in allsets)
    def sets(m):return [i+1 for i in range(n) if m>>i&1]
    if verbose:
        print('pairs',n*(n-1)//2,'minimum pair sum-of-radii squared minus center distance squared',slack)
        print('point masks',len(ms),'inclusion maximal',len(maximal),'triples tested',len(allsets),'maximum hit',hit)
        print('maximal masks (1-based):',[sets(m) for m in maximal])
    assert hit==18
    four=next(combo for combo in combinations(maximal,4) if (combo[0]|combo[1]|combo[2]|combo[3])==(1<<n)-1)
    if verbose:print('four suffice by masks',[sets(m) for m in four])
    return hit
if __name__=='__main__':
    f=Path(__file__).with_name('lower.txt')
    disks=[tuple(map(int,line.split())) for line in f.read_text(encoding='ascii').splitlines()]
    assert len(disks)==19
    check(disks)
    print('PASS')

