"""Optional offline checks on the output of rebuild.py. All paths are supplied explicitly."""
from rebuild import *

parser=arguments(__doc__)
parser.add_argument('stage',choices=['export','graph','kernel','compare','negative','all'])
args=parser.parse_args()
b=Build(args,new=False)
out=b.out
manifest=json.loads((out/'build.json').read_bytes())
assert manifest['lean_sha256']==sha(b.exe('lean')) and manifest['packages']==locks
assert len(manifest['modules'])==len(manifest['oleans'])==48
for n,h in manifest['modules'].items():
    assert sha(src/n)==sha(out/n)==h,n
    assert sha((out/n).with_suffix('.olean'))==manifest['oleans'][n[:-5]],n

def export(name,mod,names):
    f=out/(name+'.ndjson')
    with f.open('wb') as dest,(out/(name+'.export.log')).open('wb') as err:
        sp.run([b.exe('leanexport'),mod,'--',*names],env=b.env,cwd=out,stdout=dest,stderr=err,check=True)
    log(name,f.stat().st_size,sha(f))
    return sha(f)

def do_export():
    log('leanexport',sha(b.exe('leanexport')))
    hashes={}
    hashes['original']=export('original','Natural',roots)
    hashes['full']=export('full','Independent',extended)
    # The target is compiled only after both solutions have been exported.
    shutil.copyfile(base/'audit/Challenge.lean',out/'Challenge.lean')
    b.lean('Challenge')
    hashes['challenge']=export('challenge','Challenge',targets)
    (out/'exports.json').write_text(json.dumps(hashes,indent=2)+'\n')

def graph():
    for n in ['Integrity.lean','Probe.lean']:
        shutil.copyfile(base/'audit'/n,out/n)
    lean=[b.exe('lean'),'-j1','-s131072','--run']
    b.call(lean+['Integrity.lean'],'integrity')
    for name,mod in [('original','Natural'),('full','Independent')]:
        b.call(lean+['Probe.lean',mod,name,name+'.ndjson'],name+'.probe')
    s=b.call([sys.executable,'-B','-X','utf8',str(base/'audit/closure.py'),str(b.bin),
              *map(str,b.libs)],'closure')
    log(s)

def kernel():
    def run(tool):
        log(tool,sha(b.exe(tool)))
        s=b.call([b.exe(tool),'--from-export','original.ndjson'],'original.'+tool)
        assert 'accepts the solution' in s
    with cf.ThreadPoolExecutor(min(2,b.jobs)) as pool:
        list(pool.map(run,['leanchecker','leanchecker-paranoid']))

def compare():
    for tool in ['con-ron','con-leche']:
        log(tool,sha(b.exe(tool)))
        s=b.call([b.exe(tool),'--verified',f'--jobs={b.jobs}','--compare','challenge.ndjson','full.ndjson'],
                 'compare.'+tool)
        assert all('axiom '+n+' justified by the solution' in s for n in targets)

def negative():
    bad=(src/'Statement.lean').read_text().replace('Pierce 4','Pierce 3')
    assert bad.count('Pierce 3')==4
    (out/'Wrong.lean').write_text(bad+'\n'+(base/'audit/Challenge.lean').read_text().split('\n',1)[1])
    b.lean('Wrong')
    export('wrong','Wrong',targets)
    s=b.call([b.exe('con-ron'),'--verified',f'--jobs={b.jobs}','--compare','wrong.ndjson','full.ndjson'],
             'wrong.compare',expect=1)
    assert 'rejected: axiom AuditG.solution is not justified' in s and 'AuditG.Upper' in s
    log('Expected rejection of the false three-point target')

for name,task in [('export',do_export),('graph',graph),('kernel',kernel),('compare',compare),('negative',negative)]:
    if args.stage in (name,'all'):
        if name!='export':
            hashes=json.loads((out/'exports.json').read_bytes())
            assert set(hashes)=={'original','full','challenge'}
            assert all(sha(out/(n+'.ndjson'))==h for n,h in hashes.items())
        task()
        log('PASS',name)
