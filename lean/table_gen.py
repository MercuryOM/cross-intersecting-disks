from pathlib import Path
zones=[(4770,4980,5176,5435),(4980,5200,5100,5663),(5200,5420,4715,5892),(5420,5660,4315,6142),(5660,5820,4070,6309),(5820,5950,3880,6445)]
direct=[tuple(map(int,s.split()[:4])) for s in Path('direct.txt').read_text().splitlines()]
faces={s.split()[0]:s.split()[1:] for s in Path('faces.txt').read_text().splitlines()}
def seq(xs):return ' '.join(map(str,xs))
def join(xs):
 if len(xs)==1:return xs[0]
 return '('+join(xs[:len(xs)//2])+' ∧\n  '+join(xs[len(xs)//2:])+')'
def sel(i,n):
 if n==1:return ''
 if i<n//2:return '.1'+sel(i,n//2)
 return '.2'+sel(i-n//2,n-n//2)
def split(j,k,u,v):return '(cut'+'ADUW'[j]+' '+str(k)+'\n    '+u+'\n    '+v+')'
def dtree(box):
 if box in direct:
  i=len(assumptions)
  assumptions.append('DSafe '+seq(box))
  return '(directLeaf (by decide) #'+str(i)+'!)'
 rows=[b for b in direct if all(b[j]>=box[j] and b[j+1]<=box[j+1] for j in (0,2))]
 for j in (0,2):
  for k in sorted(set(t[j] for t in rows)):
   if k==box[j] or any(t[j]<k<t[j+1] for t in rows):continue
   x,y=list(box),list(box)
   x[j+1]=y[j]=k
   return split(j//2,k,dtree(tuple(x)),dtree(tuple(y)))
 raise ValueError(box)
short={}
def ftree(tag,box):
 q='true' if tag[1]=='b' else 'false'
 if tag in faces:
  if faces[tag]:
   i=len(assumptions)
   assumptions.append('FSafe '+q+' '+seq(box))
   return '(faceLeaf (by decide) #'+str(i)+'!)'
  ns=[]
  for a in box[4:6]:
   for c in box[6:]:
    key=f'{q} {box[0]} {a} {c}'
    if key not in short:short[key]='sh'+str(len(short))
    ns.append(short[key])
  return '(excluded '+seq(ns)+')'
 j=int(next(t for t in faces if t.startswith(tag))[len(tag)])//2
 k=(box[2*j]+box[2*j+1])//2
 x,y=box.copy(),box.copy()
 x[2*j+1]=y[2*j]=k
 return split(j,k,ftree(tag+str(2*j),x),ftree(tag+str(2*j+1),y))
header='import Cover\nnamespace G\nset_option maxHeartbeats 3000000\n'
s=''
def term(t):
 for i in range(len(assumptions)):t=t.replace('#'+str(i)+'!','h'+sel(i,len(assumptions)))
 return t
for i,box in enumerate([(4142,4770,5176,8391),(5950,7072,2480,10000)]+[(l,r,e,10000) for l,r,d,e in zones]):
 assumptions=[]
 t=dtree(box)
 s+=f'def D{i} : Prop :=\n  '+join(assumptions)+f'\ntheorem rect{i} (h : D{i}) : Rect '+seq(box)+' :=\n  '+term(t)+'\n'
for i,box in enumerate(zones):
 assumptions=[]
 ts=[ftree(str(i)+q,list(box)+[0,1024,0,1024]) for q in 'ab']
 s+=f'def F{i} : Prop :=\n  '+join(assumptions)+f'\ntheorem band{i} (h : F{i}) : Band '+seq(box)+' := by\n  intro b; cases b\n  · exact '+term(ts[0])+'\n  · exact '+term(ts[1])+'\n'
s=''.join(f'theorem {n} : Short {key} := by norm_num [Short,ct,co,si,norm3,face,unit,vec]\n' for key,n in short.items())+s
Path('Tables.lean').write_text(header+s+'#print axioms band3\nend G\n',encoding='utf8')
print('Distinct radius bounds',len(short))

