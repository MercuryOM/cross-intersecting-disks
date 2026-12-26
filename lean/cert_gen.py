from pathlib import Path
from math import isqrt
import re
from table_gen import zones,seq,faces
def tri(n):return 10**8-n*n,20000*n,10**8+n*n
def tup(*v):return '⟨'+','.join(map(str,v))+'⟩'
def det(a,b,c):
 x,y,z=a
 i,j,k=b
 u,v,w=c
 return x*(j*w-k*v)+y*(k*u-i*w)+z*(i*v-j*u)
def sq(v):return sum(x*x for x in v)
def four(V,W=None):
 if W is None:W=[abs(det(*(V[:i]+V[i+1:]))) for i in range(4)]
 return tup(*(tup(tup(*v),isqrt(sq(v)-1)+1,w) for v,w in zip(V,W)))
def join(xs):
 if len(xs)==1:return xs[0]
 return tup(join(xs[:len(xs)//2]),join(xs[len(xs)//2:]))
data={}
for line in Path('direct.txt').read_text().splitlines():
 *nums,t=line.split()
 l,r,d,e,p,q=map(int,nums)
 a,b,_=tri(p)
 c,s,_=tri(q)
 V=[(a,j*b,0) if t=='E' else (a,0,j*b) for j in [-1,1]]+[(-c,j*s,0) for j in [-1,1]]
 data['DSafe '+seq([l,r,d,e])]=four(V,[c,c,a,a])
for tag,v in faces.items():
 if not v:continue
 V=[list(map(int,v[i:i+3])) for i in range(0,12,3)]
 H=1024
 box=[*zones[int(tag[0])],0,H,0,H]
 for ch in tag[2:]:
  j=int(ch)
  box[j^1]=(box[j]+box[j^1])//2
 l,r,d,e,a,b,c,f=box
 q=tag[1]=='b'
 Xs=[(10*(2*t-H)*H,15*t*(w if q else H),15*(H-t)*(H if q else w)) for t in (a,b) for w in (c,f)]
 data['FSafe '+str(q).lower()+' '+seq(box)]=four(V)+' '+seq([isqrt((sq(X)-(6*H*H)**2)*10**12)+1 for X in Xs])
tables=Path('Tables.lean').read_text(encoding='utf8')
terms=[]
chunks=[]
for typ,num in [('D',8),('F',6)]:
 for i in range(num):
  key=typ+str(i)
  portion=tables.split('def '+key+' : Prop :=')[1].split('theorem')[0]
  names=re.findall(r'[DF]Safe [a-z0-9 ]+',portion)
  proofs=[]
  chunk=[]
  for j,name in enumerate(names):
   name=name.strip()
   ident='result'+key+'_'+str(j)
   proof='verify'+typ+name[5:]+' '+data.pop(name)
   chunk.append('theorem '+ident+' : '+proof+' = true := by decide +kernel\n')
   proofs.append('(use'+typ+' '+ident+')')
   if len(chunk)==8:chunks.append(chunk);chunk=[]
  if chunk:chunks.append(chunk)
  terms.append('theorem done'+key+' : '+key+' := '+join(proofs)+'\n')
assert not data
groups=[[] for i in range(12)]
for i,ch in enumerate(chunks):groups[i%len(groups)].extend(ch)
for i,ch in enumerate(groups):
 Path(f'Batch{i}.lean').write_text('import Raw\nnamespace G.Poly\nset_option maxHeartbeats 10000000\n'+''.join(ch)+'end G.Poly\n',encoding='utf8')
Path('Complete.lean').write_text('import Bridge\n'+''.join(f'import Batch{i}\n' for i in range(len(groups)))+'import Near\nimport Lower\nnamespace G\nopen Poly\nset_option maxHeartbeats 3000000\n'+''.join(terms)+"""
theorem verifiedTables : TablesOK := ⟨doneD0,doneD1,doneD2,doneD3,doneD4,doneD5,doneD6,doneD7,
  doneF0,doneF1,doneF2,doneF3,doneF4,doneF5⟩
theorem upper : Claim 4 := four smallProof nearProof verifiedTables
theorem exactFour : Claim 4 ∧ ¬ Claim 3 := ⟨upper,Lower.sharp⟩
#print axioms verifiedTables
#print axioms upper
#print axioms exactFour
end G
""",encoding='utf8')

