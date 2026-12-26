"""Independent lower check. All candidates from the rightmost extremum argument,
using only the disk data. No reliance on the forbidden-triple file or floating point."""
import collections, json, re, sys
from pathlib import Path
if not __debug__ or not sys.flags.utf8_mode:
    raise SystemExit("Use -B -X utf8 without -O")
out=Path(sys.argv[1]).resolve(strict=True)
log=print
from itertools import combinations,combinations_with_replacement
assert __debug__
D=[tuple(map(int,r.split())) for r in (out/'lower.txt').read_text().splitlines()]
n=len(D); assert len(set(D))==n==19 and all(r>0 for x,y,r in D)
def sq(i,j):
 x,y,_=D[i];a,b,_=D[j]
 return (x-a)**2+(y-b)**2
def le0(a,b,t):
 # a + b*sqrt(t) <= 0
 assert t>=0
 if b==0 or t==0:return a<=0
 if b>0:return a<=0 and b*b*t<=a*a
 return a<=0 or a*a<=b*b*t
candidates={}
def test(label,x,b,y,d,t,h):
 mask=0
 for i,(X,Y,R) in enumerate(D):
  u=x-X*h;v=y-Y*h
  if le0(u*u+v*v+(b*b+d*d)*t-(h*R)**2,2*(u*b+v*d),t):mask|=1<<i
 candidates[label]=mask
 return mask
for i,(x,y,r) in enumerate(D):
 assert test(('right',i),x+r,0,y,0,0,1)&(1<<i)
slacks=[]
for i,j in combinations(range(n),2):
 x,y,r=D[i]; X,Y,R=D[j]
 L=sq(i,j);slacks.append((r+R)**2-L)
 assert slacks[-1]>=0
 if L==0:continue
 A=r*r-R*R+L; B=4*r*r*L-A*A
 if B<0:continue
 for sign in (1,-1):
  m=test((i,j,sign),2*L*x+A*(X-x),sign*(y-Y),2*L*y+A*(Y-y),sign*(X-x),B,2*L)
  assert (m&(1<<i)) and (m&(1<<j))
masks=set(candidates.values())
maximal=sorted(m for m in masks if not any((m|k)==k and k!=m for k in masks))
log('all pairs',len(slacks),'min slack',min(slacks),'candidates',len(candidates),'unique',len(masks),'maximal',len(maximal),collections.Counter(k.bit_count() for k in maximal))
triples=list(combinations_with_replacement(maximal,3))
best=max((a|b|c).bit_count() for a,b,c in triples)
assert best<n
quad=next((a,b,c,d) for a,b,c in triples for d in maximal if (a|b|c|d).bit_count()==n)
log('triples',len(triples),'maximum covered',best,'4 witness (0-based)',[next(k for k,m in candidates.items() if m==v) for v in quad])
(out/'maximal.json').write_text(json.dumps({str(k):[i for i in range(n) if m>>i&1] for k,m in candidates.items() if m in maximal},indent=1))
# Separate audit of the supplied certificates and unused deficit column.
wc=collections.Counter();seen=set()
for row in (out/'weights.tsv').read_text().splitlines()[1:]:
 a,b,c,x,y,z,h=map(int,row.split())
 I=(a-1,b-1,c-1);w=(x,y,z)
 assert len(set(I))==3 and min(I)>=0 and max(I)<n and min(w)>0
 gap=sum(w[i]*w[j]*sq(I[i],I[j]) for i,j in combinations(range(3),2))-sum(w)*sum(v*D[i][2]**2 for i,v in zip(I,w))
 assert gap>0 and not any(all(m>>i&1 for i in I) for m in maximal)
 wc['certificates']+=1;wc['deficit equal']+=gap==h;seen.add(tuple(sorted(I)))
allbad={I for I in combinations(range(n),3) if not any(all(m>>i&1 for i in I) for m in maximal)}
log(wc,'distinct',len(seen),'all forbidden',len(allbad),'unlisted',len(allbad-seen))
assert seen==allbad and len(seen)==wc['certificates']==wc['deficit equal']==402
assert len(maximal)==28 and len(triples)==4060 and best==18
# A short explicit cover, using the plus sign in the boundary formula.
labels=[(4,7,1),(1,7,1),(1,4,1),(0,10,1)]
cover=0
for i,j,t in labels:
 mask=candidates[(i,j,t)]
 cover |= mask
 log('plus',i+1,j+1,'hits',[k+1 for k in range(n) if mask>>k&1])
assert cover==(1<<19)-1
log('PASS arrangement and weights')

