"""Fourth coordinate s is a polytope variable. Read compiled-input literal
integers from Batch statements. No call to the generators or old verifiers."""
import collections, json, re, sys
from pathlib import Path
if not __debug__ or not sys.flags.utf8_mode:
    raise SystemExit("Use -B -X utf8 without -O")
out=Path(sys.argv[1]).resolve(strict=True)
log=print
from math import gcd
from itertools import combinations,product,combinations_with_replacement
assert __debug__
def d3(x,y,z):
 a,b,c=x;d,e,f=y;g,h,i=z
 return a*(e*i-h*f)+b*(f*g-i*d)+c*(d*h-g*e)
def d4(a,b,c,d):
 A,B,C,D=a;E,F,G,H=b;I,J,K,L=c;M,N,O,P=d
 return ((A*F-B*E)*(K*P-L*O)-(A*G-C*E)*(J*P-L*N)+(A*H-D*E)*(J*O-K*N)
        +(B*G-C*F)*(I*P-L*M)-(B*H-D*F)*(I*O-K*M)+(C*H-D*G)*(I*N-J*M))
def vertex(rows):
 a,b,c,d,e=zip(*rows)
 h=d4(a,b,c,d)
 if not h:return
 X=d4(e,b,c,d);Y=d4(a,e,c,d);Z=d4(a,b,e,d);s=d4(a,b,c,e)
 f=gcd(X,Y,Z,s,h)*(1 if h>0 else -1)
 return X//f,Y//f,Z//f,s//f,h//f
def inner(v,w):
 x,y,z,s,h=v;a,b,c,t,k=w
 return h*k+s*t-x*a-y*b-z*c
def cs(i):return (10000-i)*(10000+i),20000*i,10000**2+i*i
stats=collections.Counter()
def test(rows):
 stats['systems']+=1
 vs=set()
 for active in combinations(rows,4):
  v=vertex(active)
  if v is None:continue
  x,y,z,s,h=v
  if all(x*a+y*b+z*c+s*d<=h*e for a,b,c,d,e in rows):vs.add(v)
 if not vs:stats['empty']+=1
 stats['vertices']+=len(vs)
 for v in vs:assert inner(v,v)>0
 for v,w in combinations(vs,2):
  stats['pairs']+=1
  b=inner(v,w)
  if b<0:
   stats['negative_mixed']+=1
   assert inner(v,v)*inner(w,w)>b*b
def check(line):
 text=line.split(' : verify')[1].split(' = true')[0]
 F=text[0]=='F';q='true' in text
 head,lits=text.split('⟨',1)
 l,r,d,e,*coords=map(int,re.findall(r'\d+',head))
 assert 0<l<=r<10000 and 0<d<=e<=10000
 entries=list(map(int,re.findall(r'-?\d+',lits)))
 assert len(entries)==(24 if F else 20)
 V=[tuple(entries[i:i+3]) for i in range(0,20,5)]
 weights=entries[4:20:5]
 assert min(weights)>0 and all(sum(v*w for v,w in zip(col,weights))==0 for col in zip(*V))
 for (x,y,z),t in zip(V,entries[3:20:5]):assert t>=0 and 0<x*x+y*y+z*z<=t*t
 # A recession direction is orthogonal to every site. If rank two in xy,
 # both cap inequalities below force zero z as well.
 if not any(d3(*T) for T in combinations(V,3)):
  assert all(z==0 for x,y,z in V)
  assert any(x*b-y*a for (x,y,_),(a,b,_) in combinations(V,2))
 P,Q,_=cs(l);A,B,H=cs(r)
 common=[(*v,-t,0) for v,t in zip(V,entries[3:20:5])]+[(0,0,0,-1,0),(0,0,0,Q,P)]
 extra=[[]]
 if F:
  u,v,g,h=coords
  assert 0<=u<=v<=1024 and 0<=g<=h<=1024
  extra=[]
  for (a,b),t in zip(product([u,v],[g,h]),entries[20:]):
   M=6*1024**2*10**6
   X=(2*a-1024)*(M*5//(3*1024))
   Y=a*(b if q else 1024)*(M*5//(2*1024**2))
   Z=(1024-a)*(1024 if q else b)*(M*5//(2*1024**2))
   assert t>=0 and X*X+Y*Y+Z*Z<=M*M+t*t
   extra.append([(-X,-Y,-Z,M,t)])
 stats['F' if F else 'D']+=1
 for j in (d,e):
  C,S,J=cs(j)
  rows=common+[(-C*H,0,z*S*H,A*J,B*J) for z in (-1,1)]
  for er in extra:test(rows+er)
for p in sorted(out.glob('Batch*.lean')):
 for line in p.read_text().splitlines():
  if line.startswith('theorem result'):check(line)
log(stats)
assert stats['F']==181 and stats['D']==77 and stats['systems']==1602
assert stats['vertices']==25386 and stats['pairs']==191287 and not stats['negative_mixed'] and not stats['empty']
log('PASS polytope vertex segments')

