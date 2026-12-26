"""Second integer proof, sufficient forbidden triples only. No boundary intersections."""
from itertools import combinations
from pathlib import Path
from math import gcd
if not __debug__:raise RuntimeError("Keep assertions on")
path=Path(__file__).resolve().parent
D=[tuple(map(int,t.split())) for t in (path/'lower.txt').read_text(encoding='ascii').splitlines()]
assert len(D)==19 and all(r>0 for x,y,r in D)
def delta(a,b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2
for a,b in combinations(D,2):
    assert delta(a,b)<(a[2]+b[2])**2
def separate(i,j,k):
    a,b,c=D[i],D[j],D[k]
    # Weights from the stationary point of weighted variance minus weighted radii squared.
    # Only the resulting integer inequalities matter; do not need optimality.
    ab,ac,bc=delta(a,b),delta(a,c),delta(b,c)
    m=ab+ac-bc
    P=ab+a[2]**2-b[2]**2
    Q=ac+a[2]**2-c[2]**2
    h=4*ab*ac-m*m
    y=2*ac*P-m*Q
    z=2*ab*Q-m*P
    x=h-y-z
    if min(x,y,z)<=0:return None
    g=gcd(x,y,z)
    x,y,z=x//g,y//g,z//g
    deficit=x*y*ab+x*z*ac+y*z*bc-(x+y+z)*(x*a[2]**2+y*b[2]**2+z*c[2]**2)
    if deficit>0:return x,y,z,deficit
inner=[0]+list(range(10,19))
outer=range(1,10)
cert={}
for i in inner:
    for j,k in combinations(outer,2):
        key=i,j,k
        cert[key]=separate(*key)
        assert cert[key],key
print('Each inner disk excludes every pair of outer disks:',len(cert))
for j in outer:
    key=0,j,j+9
    cert[key]=separate(*key)
    assert cert[key],key
print('With all inner disks one cannot touch any outer disk: 9 more exclusions')
for key in combinations(outer,3):
    w=separate(*key)
    if w:cert[key]=w
outer_masks=[sum(1<<(i-1) for i in key) for key in cert if all(i in outer for i in key)]
allowed=[a for a in range(512) if not any(a&m==m for m in outer_masks)]
print('forbidden outer triples',len(outer_masks),'potential masks',len(allowed))
best1=max(a.bit_count() for a in allowed)
best2=max((a|b).bit_count() for a in allowed for b in allowed)
assert best1+2<9 and best2<9
print('outer disks hit by one / two points at most:',best1,best2)
with (path/'logs'/'weights.tsv').open('w',encoding='ascii') as f:
    print('i j k wi wj wk deficit'.replace(' ','\t'),file=f)
    for key,value in cert.items():print(*(i+1 for i in key),*value,sep='\t',file=f)
print('PASS, exclusions',len(cert))

