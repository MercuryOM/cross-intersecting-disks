import sys,json,re,collections
from pathlib import Path
out=Path.cwd().resolve()
bin=Path(sys.argv[1])
libs=list(map(Path,sys.argv[2:]))
locks=json.loads((Path(__file__).resolve().parents[1]/'lean/dependencies.json').read_bytes())
roots='G.Lower.sharp G.colorful_disks G.exactFour G.upper G.witness G.witness_exact'.split()
log=print
assert __debug__
def read(stem):
 data={}
 for line in (out/(stem+'.graph')).open():
  n,(kind,(m,ds))=json.loads(line)
  assert n not in data,n
  data[n]=kind,m,set(ds)
 ns=set(data)
 assert all(ds<=ns for _,_,ds in data.values())
 assert not any(re.search(r'sorryAx|trustCompiler|ofReduce(Bool|Nat)|_native|_unsafe_rec|Lean\.reduce(Bool|Nat)',n) for n in data)
 ed=json.loads((out/'imports.json').read_text())
 if stem=='full':ed.update(Independent=['Statement','Natural'],Statement=['Mathlib.Analysis.InnerProductSpace.PiL2'])
 actual={}
 places=collections.Counter()
 dirs=[x.resolve() for x in [bin.parent/'lib/lean',*libs]]
 for line in (out/(stem+'.tsv')).read_text().splitlines():
  m,p,imps=line.split('\t');p=Path(p).resolve()
  assert m not in actual and p.is_file()
  actual[m]=(p,imps)
  if p.parent==out:
   assert m in ed and p.name==m+'.olean'
   assert [x for x in imps.split() if x!='Init']==ed[m],(m,imps,ed[m])
   places['project']+=1
  else:
   allowed=[k for k,root in enumerate(dirs) if p.is_relative_to(root)]
   assert len(allowed)==1,p
   j=allowed[0];places['toolchain' if j==0 else locks[j-1]['name']]+=1
 assert places['project']==len(ed)
 assert all(m in actual for _,m,_ in data.values())
 local={n for n,(_,m,_) in data.items() if m in ed}
 own={}
 for line in (out/(stem+'.decls')).read_text().splitlines():
  mod,kind,unsafe,n=line.split('\t')
  assert unsafe=='false' and kind not in ['axiom','opaque'] and (kind!='bad-def' or n=='G.Poly.clip._unsafe_rec'),n
  if n in own:
   assert n=='G.vec.eq_1' and {mod,own[n][0]}=={'Sphere','Vertex'} and kind==own[n][1]=='thm'
   assert 'sameType=true sameProof=true fullRecord=true' in (out/'integrity.log').read_text()
   if data[n][1]!=mod:continue
  own[n]=(mod,kind)
 assert local<=set(own)
 assert 'G.Poly.clip._unsafe_rec' not in ns
 ax={n for n,(k,m,ds) in data.items() if k=='axiom'}
 assert ax=={'propext','Classical.choice','Quot.sound'}
 log(stem,'modules',len(actual),places,'compiled local declarations',len(own),'exported local',len(local),'all',len(ns),'edges',sum(len(t[2]) for t in data.values()),'axioms',sorted(ax))
 log('origins',[(n,data[n][:2]) for n in ['Metric.closedBall','EuclideanSpace','Real','Finset.card','Finite','Classical.choice','Quot.sound','propext'] if n in data])
 decls=set()
 for mod in ed:
  txt=(out/(mod+'.lean')).read_text()
  ns0=re.findall(r'^namespace (\S+)',txt,re.M)[0]
  for t in re.findall(r'^theorem (\S+)',txt,re.M):
   decls.add(ns0+'.'+t)
 missing=decls-ns
 log('source theorems',len(decls),'outside export',sorted(missing))
 (out/(stem+'.omitted.tsv')).write_text('\n'.join('\t'.join((*own[n],n)) for n in sorted(set(own)-local)))
 (out/(stem+'.local.tsv')).write_text('\n'.join('\t'.join((*own[n],n,','.join(sorted(data[n][2]&local)))) for n in sorted(local)))
 keys=list(roots)
 if stem=='full':keys+=['AuditG.solution','AuditG.tight','AuditG.both','AuditG.exactSites']
 def walk(names):
  todo=list(names);seen=set()
  while todo:
   n=todo.pop()
   if n in seen:continue
   seen.add(n);todo.extend(data[n][2]-seen)
  return seen
 reach=walk(keys)
 assert all(data[n][0]=='rec' for n in ns-reach)
 log('union',len(reach),'outside union',len(ns-reach),collections.Counter(data[n][0] for n in ns-reach))
 (out/(stem+'.extras.tsv')).write_text('\n'.join('\t'.join((data[n][0],data[n][1],n)) for n in sorted(ns-reach)))
 results={n for n in local if re.fullmatch(r'G\.Poly\.result[DF]\d+_\d+',n)}
 assert len(results)==258 and results<=walk(['G.upper'])
 log('direct',len([n for n in results if 'resultD' in n]),'faces',len([n for n in results if 'resultF' in n]))
 assert 'G.verifiedTables' in walk(['G.upper']) and 'G.smallProof' in data['G.upper'][2] and 'G.nearProof' in data['G.upper'][2]
 assert not any(n.startswith('G.Lower.') for n in walk(['G.upper','G.colorful_disks']))
 assert 'G.upper' not in walk(['G.Lower.sharp','G.witness'])
 assert 'G.Lower.impossible' in walk(['G.witness']) and 'G.Lower.forbid' in walk(['G.witness'])
 assert 'G.Poly.check_ok' in walk(['G.upper']) and 'G.Poly.clip' in walk(['G.upper'])
 assert not (decls & ns - reach)
 for n in keys:
  assert data[n][0]=='thm'
  v=walk([n])
  assert v&ax==ax
  log(n,len(v),len(v&local),len(v&results),len({data[x][1] for x in v}))
  (out/(n+'.txt')).write_text('\n'.join(sorted(v)))
 more={n for n in decls&ns if n not in results and not re.fullmatch(r'G\.sh\d+',n)}
 with (out/(stem+'.roots.tsv')).open('w') as f:
  print('root','total','local','table proofs','axioms','modules',sep='\t',file=f)
  for n in sorted(more):
   v=walk([n])
   print(n,len(v),len(v&local),len(v&results),','.join(sorted(ax&v)),','.join(sorted({data[x][1] for x in v&local})),sep='\t',file=f)
 log('reachable explicit non-leaf theorems audited',len(more))
 return data
assert (out/'full.ndjson').open('rb').read((out/'original.ndjson').stat().st_size)==(out/'original.ndjson').read_bytes()
log('Original export is a byte-for-byte prefix of full export')
g=read('original')
h=read('full')
assert all(h[n]==d for n,d in g.items())
log('PASS unchanged subgraph',len(g),'extra in full',len(h)-len(g))

