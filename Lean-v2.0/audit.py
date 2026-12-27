"""Offline: regenerate, rebuild without local oleans, export and check the whole proof closure."""
from pathlib import Path
import subprocess as sp,sys,os,shutil,tempfile,json,time,hashlib,re,concurrent.futures as cf
root=Path(__file__).resolve().parent
assert __debug__, 'Run without -O'
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def log(*a):
 s=' '.join(map(str,a))
 print(s,flush=True)
 with (wd/'audit.txt').open('a',encoding='utf8') as f:print(s,file=f)
def run(cmd,out):
 t=time.monotonic()
 log('START',Path(cmd[0]).name,*cmd[1:])
 with (wd/out).open('wb') as f:
  rc=sp.call(cmd,env=env,cwd=wd,stdout=f,stderr=sp.STDOUT,creationflags=sp.CREATE_NO_WINDOW)
 log('EXIT',rc,out,round(time.monotonic()-t,2))
 if rc:raise RuntimeError(out)
def compile_all():
 modules={p.stem for p in wd.glob('*.lean')}
 deps={}
 for name in modules:
  src=(wd/(name+'.lean')).read_text(encoding='utf8')
  deps[name]={n for n in re.findall(r'^import (\S+)',src,re.M) if not n.startswith('Mathlib.')}
  assert deps[name]<=modules
 reach={'Natural'}
 while True:
  more=reach.union(*(deps[m] for m in reach))
  if more==reach:break
  reach=more
 assert reach==modules, modules-reach
 def compile_one(name):
  if not build(name):raise RuntimeError(name)
  txt=(wd/(name+'.log')).read_text(encoding='utf8')
  assert 'warning:' not in txt,name
  axs=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',txt)
  assert len(axs)==(wd/(name+'.lean')).read_text(encoding='utf8').count('#print axioms'),name
  assert all(set(a.split(', '))<=expected for a in axs),name
  return name
 done=set()
 todo=set(modules)
 with cf.ThreadPoolExecutor(int(os.getenv('G_JOBS','5'))) as pool:
  pending=set()
  while todo or pending:
   ready=sorted((m for m in todo if deps[m]<=done),key=lambda m:(m.startswith(('Tile','Blue')),m))
   for name in ready[:pool._max_workers-len(pending)]:
    todo.remove(name)
    pending.add(pool.submit(compile_one,name))
   assert pending
   finished,pending=cf.wait(pending,return_when=cf.FIRST_COMPLETED)
   for f in finished:
    name=f.result()
    done.add(name)
    log('PASS',name,sha(wd/(name+'.lean')))
 log('CLEAN BUILD',len(done),'modules')
def inspect(p):
 names={0:''}
 found=set()
 ax=set()
 local=[]
 with p.open('rb') as f:
  meta=json.loads(next(f))['meta']
  for line in f:
   if line.startswith(b'{"in":'):
    e=json.loads(line);r=e.get('str',e.get('num'))
    prefix=names[r['pre']]
    names[e['in']]=prefix+('.' if prefix else '')+str(r.get('i',r.get('str')))
   elif line.startswith((b'{"thm":',b'{"axiom":',b'{"def":',b'{"opaque":')):
    [(kind,r)]=json.loads(line).items()
    name=names[r['name']]
    if kind=='axiom':ax.add(name)
    if kind=='thm' and name in required:found.add(name)
    if name.startswith('G.'):local.append(kind+' '+name)
    assert not r.get('isUnsafe',False) and r.get('safety','safe')=='safe'
 assert found==required and ax==expected,(found,ax)
 (wd/'closure.txt').write_text('\n'.join(sorted(local)),encoding='utf8')
 chain={'G.'+s for s in ['simpleSwitch','dispatch','doubleZoom','Polar.zoom','Polar.expand','Polar.edge','folded','strip0','strip1','strip2','six','verify_ok','E_layout','T_layout','equality_E','east','spaceLine','Grid.run_ok','Grid.allE','Grid.allT','Lower.noThree','smallProof']}
 chain.update('G.Grid.passTile'+str(i) for i in range(39))
 chain.update('G.ok'+str(i) for i in range(1,20))
 missing={'thm '+s for s in chain}-set(local)
 assert not missing,missing
 assert not any(k in local for k in ['thm G.verifiedTables','thm G.four','thm G.nearProof'])
 log('DEPENDENCIES',len(chain),'mandatory internal theorems present')
 log('EXPORT',meta,p.stat().st_size,sha(p))
 log('ROOTS',sorted(found),'AXIOMS',sorted(ax),'LOCAL',len(local))
required={'G.colorful_disks','G.witness','G.witness_exact','G.exactFour','G.upper','G.Lower.sharp'}
expected={'propext','Classical.choice','Quot.sound'}
if __name__=='__main__':
 wd=Path(tempfile.mkdtemp(prefix='clean-',dir=root))
 print(wd,flush=True)
 files=[*root.glob('*.lean'),*[root/n for n in ['build.py','audit.py','dependencies.json','lean-toolchain','lower.txt','weights.tsv','sites.txt','lower_gen.py','edge_gen.py','grid_gen.py','tile_gen.py']]]
 manifest={p.name:sha(p) for p in files}
 for p in files:shutil.copyfile(p,wd/p.name)
 (wd/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True))
 sys.path.insert(0,str(wd))
 from build import env,binDir,packages,build
 assert Path(env['LEAN_PATH'].split(';')[0])==wd
 log('LEAN',sp.check_output([binDir/'lean.exe','--version'],env=env).decode().strip())
 for script in ['lower_gen','grid_gen','tile_gen','edge_gen']:run([sys.executable,'-B','-X','utf8',script+'.py'],script+'.log')
 assert all(sha(wd/n)==h for n,h in manifest.items())
 log('REGENERATED','identical')
 compile_all()
 assert all(sha(wd/n)==h==sha(root/n) for n,h in manifest.items())
 run([binDir/'leanexport.exe','Natural','--',*sorted(required)],'proof.ndjson')
 inspect(wd/'proof.ndjson')
 def replay(name):
  run([binDir/(name+'.exe'),'--from-export','proof.ndjson'],name+'.log')
  assert 'Lean default kernel accepts the solution' in (wd/(name+'.log')).read_text(encoding='utf8')
 with cf.ThreadPoolExecutor(2) as pool:
  list(pool.map(replay,['leanchecker','leanchecker-paranoid']))
 log('PASS',wd.name)

