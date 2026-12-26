"""Cross-index exact row parameters and site rays with the generated Lean proof names."""
from pathlib import Path
import re, sys
from collections import Counter
if not __debug__ or not sys.flags.utf8_mode:
    raise SystemExit('Use -B -X utf8 without -O')
base=Path(__file__).resolve().parents[1]
lean=base/'lean'
zones=[(4770,4980,5176,5435),(4980,5200,5100,5663),(5200,5420,4715,5892),
       (5420,5660,4315,6142),(5660,5820,4070,6309),(5820,5950,3880,6445)]
leaves={}
short={}
for p in [*sorted(lean.glob('Batch*.lean')),lean/'Tables.lean']:
    for i,line in enumerate(p.read_text().splitlines(),1):
        m=re.match(r'^theorem (\S+) : (verifyD|verifyF|Short) (.+)$',line)
        if not m:continue
        name,kind,rest=m.groups()
        ref=p.name+'#L'+str(i)
        fields=rest.split(' :=')[0].split('⟨')[0].split()
        if kind=='Short':
            assert tuple(fields) not in short
            short[tuple(fields)]=('G.'+name,ref)
        else:
            rays=list(map(int,re.findall(r'-?\d+',line[line.index('⟨'):])))
            xyz=[rays[j:j+3] for j in range(0,20,5)]
            assert tuple(fields) not in leaves
            leaves[tuple(fields)]=('G.Poly.'+name,ref,xyz)
assert len(short)==121 and len(leaves)==258
used=set()
rows=['file\tline\tkind\tcode\tbox (A D [1024u 1024w])\tdeclarations\tsource lines']
counts=Counter()
for file in ['direct.txt','faces.txt']:
    for no,line in enumerate((base/file).read_text().splitlines(),1):
        fields=line.split()
        if file=='direct.txt':
            *box,p,q,tag=fields
            p,q=int(p),int(q)
            a,b,c,d=10**8-p*p,20000*p,10**8-q*q,20000*q
            rays=[[a,j*b,0] if tag=='E' else [a,0,j*b] for j in (-1,1)]+[[-c,j*d,0] for j in (-1,1)]
            key=tuple(box)
            kind='direct'
        else:
            tag,*v=fields
            box=[*zones[int(tag[0])],0,1024,0,1024]
            for digit in tag[2:]:
                k=int(digit)
                box[k^1]=(box[k]+box[k^1])//2
            flag=str(tag[1]=='b').lower()
            box=list(map(str,box))
            key=(flag,*box)
            rays=[list(map(int,v[j:j+3])) for j in range(0,len(v),3)]
            kind='face' if rays else 'excluded'
            counts[int(tag[0]),kind]+=1
        if rays:
            name,ref,xyz=leaves.pop(key)
            assert xyz==rays,(file,no)
        else:
            refs=[short[flag,box[0],u,w] for u in box[4:6] for w in box[6:8]]
            used.update(refs)
            name,ref=map(','.join,zip(*refs))
        rows.append('\t'.join([file,str(no),kind,tag,' '.join(box),name,ref]))
assert not leaves and len(used)==121 and len(rows)==318
assert [(counts[i,'excluded'],counts[i,'face']) for i in range(6)]==[(3,28),(4,18),(9,31),(19,50),(13,28),(11,26)]
data=('\n'.join(rows)+'\n').encode()
if len(sys.argv)==2:
    with Path(sys.argv[1]).open('xb') as f:f.write(data)
else:
    assert data==(base/'evidence/rows.tsv').read_bytes()
print('PASS 317 rows, 258 exact ray matches, 121 shared corner bounds')
