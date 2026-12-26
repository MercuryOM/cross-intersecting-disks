"""Offline Lean build. Launch using Python -B -X utf8 with assertions enabled."""
from pathlib import Path
import argparse, collections, concurrent.futures as cf, hashlib, json, os, re, shutil, subprocess as sp, sys, time

if not __debug__ or sys.version_info < (3,11) or not sys.flags.utf8_mode:
    raise SystemExit('Use Python >= 3.11 with -B -X utf8 and assertions enabled.')
base=Path(__file__).resolve().parent
src=base/'lean'
locks=json.loads((src/'dependencies.json').read_bytes())
roots='G.Lower.sharp G.colorful_disks G.exactFour G.upper G.witness G.witness_exact'.split()
targets=['AuditG.solution','AuditG.tight','AuditG.both']
extended=roots+['AuditG.exactSites']+targets
generated={f'Batch{i}.lean' for i in range(12)}|{'Complete.lean','Lower.lean','Sat.lean','Root.lean','Tables.lean'}

def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def log(*xs):
    print(*xs,flush=True)

def arguments(description=__doc__):
    p=argparse.ArgumentParser(description=description)
    p.add_argument('work',type=Path,help='build directory')
    p.add_argument('--bin',type=Path,required=True,help='real Lean toolchain bin directory')
    pkg=p.add_mutually_exclusive_group(required=True)
    pkg.add_argument('--packages',type=Path,help='flat directory containing all nine packages')
    pkg.add_argument('--mathlib',type=Path,help='mathlib checkout with its own .lake/packages')
    p.add_argument('--jobs',type=int,default=3)
    return p

class Build:
    def __init__(self,args,new):
        self.out=out=args.work.resolve()
        if new:out.mkdir(parents=True,exist_ok=False)
        else:assert (out/'build.json').is_file()
        self.jobs=args.jobs
        assert self.jobs>0 and os.pathsep not in str(out)
        self.bin=args.bin.resolve(strict=True)
        assert (self.bin.parent/'lib/lean/Init.olean').is_file(),'Use the real toolchain, not shims'
        if args.mathlib:
            m=args.mathlib.resolve(strict=True)
            packages=[m]+[m/'.lake/packages'/p['name'] for p in locks[1:]]
        else:
            packages=[args.packages.resolve(strict=True)/p['name'] for p in locks]
        self.libs=[d/'.lake/build/lib/lean' for d in packages]
        assert all(os.pathsep not in str(d) for d in self.libs)
        env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN','LAKE','PYTHON','GIT_'))}
        env.update(TEMP=str(out),TMP=str(out),TMPDIR=str(out),PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1',
                   GIT_OPTIONAL_LOCKS='0',LEAN_PATH=os.pathsep.join(map(str,[out,*self.libs])))
        env['PATH']=str(self.bin)+os.pathsep+env['PATH']
        self.env=env
        self.version=sp.check_output([self.exe('lean'),'--version'],cwd=out,env=env).decode().strip()
        log(self.version)
        tag=(src/'lean-toolchain').read_text().strip().split(':v')[-1]
        assert 'version '+tag+',' in self.version and '4b0b4e960f459d46bcc702df65fcda065cba602f' in self.version
        for p,d,lib in zip(locks,packages,self.libs):
            head=sp.check_output(['git','--no-optional-locks','-C',str(d),'rev-parse','HEAD'],cwd=out,env=env).decode().strip()
            assert head==p['rev'],(p['name'],head,p['rev'])
            assert lib.is_dir() or p['name']=='Cli',(p['name'],'missing compiled library')
            log(p['name'],head)

    def exe(self,name):
        path=self.bin/(name+('.exe' if os.name=='nt' else ''))
        if not path.is_file():raise FileNotFoundError(f'{name} missing in --bin')
        return path

    def call(self,cmd,name,expect=0):
        t=time.monotonic()
        path=self.out/(name+'.log')
        with path.open('wb') as f:
            rc=sp.call(cmd,cwd=self.out,env=self.env,stdout=f,stderr=sp.STDOUT)
        txt=path.read_text(errors='replace')
        log(name,'exit',rc,'seconds',round(time.monotonic()-t,2))
        if rc!=expect:raise RuntimeError(name+' failed\n'+txt[-1800:])
        return txt

    def lean(self,name):
        txt=self.call([self.exe('lean'),'-j1','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false',
                       '-o',name+'.olean',name+'.lean'],name)
        assert not re.search('warning:|error:|sorryAx|ofReduceBool|trustCompiler|_native',txt),name
        ax=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',txt)
        assert len(ax)==(self.out/(name+'.lean')).read_text().count('#print axioms'),name
        assert all(set(re.split(r',\s*',a))<={'Classical.choice','propext','Quot.sound'} for a in ax),name

    def compile(self):
        out=self.out
        for p in [base/'direct.txt',base/'faces.txt',base/'lower.txt',base/'logs/weights.tsv',
                  *src.glob('*_gen.py'),*src.glob('*.lean')]:
            if p.name not in generated:shutil.copyfile(p,out/p.name)
        for name in ['root_gen','lower_gen','cert_gen']:
            self.call([sys.executable,'-B','-X','utf8',name+'.py'],name)
        for n in generated:
            p=out/n
            # Preserve the reference byte convention on all platforms.
            p.write_bytes(p.read_bytes().replace(b'\r\n',b'\n').replace(b'\n',b'\r\n'))
            assert sha(p)==sha(src/n),n
        log('regenerated',len(generated),'byte-identical')
        files=sorted(out.glob('*.lean'))
        assert len(files)==48 and not list(out.glob('*.olean'))
        imports={}
        for p in files:
            assert sha(p)==sha(src/p.name)
            s=p.read_text()
            assert not re.search(r'\b(sorry|admit|axiom|bv_decide|native_decide|unsafe|run_cmd|elab|extern|implemented_by|opaque|partial|initialize|syntax|macro|meta|trustCompiler|ofReduceBool|sorryAx)\b|#(eval|exit)|skipKernelTC|[\u202a-\u202e\u2066-\u2069]',s),p
            imports[p.stem]=re.findall(r'^import (\S+)',s,re.M)
        assert imports['Independent']==['Statement','Natural']
        assert imports['Statement']==['Mathlib.Analysis.InnerProductSpace.PiL2']
        local={k:{x for x in v if not x.startswith('Mathlib.')} for k,v in imports.items()}
        seen={'Natural'}
        while any(local[k]-seen for k in seen):seen.update(set.union(*(local[k] for k in seen)))
        assert seen==set(local)-{'Independent','Statement'}
        (out/'imports.json').write_text(json.dumps({k:imports[k] for k in sorted(seen)},indent=2))
        with cf.ThreadPoolExecutor(self.jobs) as pool:
            todo,done,pending=set(local),set(),{}
            while todo or pending:
                ready=sorted([k for k in todo if local[k]<=done],key=lambda k:(k.startswith('Batch'),k))
                for k in ready[:self.jobs-len(pending)]:
                    todo.remove(k)
                    pending[pool.submit(self.lean,k)]=k
                assert pending,'cyclic imports'
                for f in cf.wait(pending,return_when=cf.FIRST_COMPLETED)[0]:
                    f.result()
                    done.add(pending.pop(f))
        report=dict(version=self.version,lean_sha256=sha(self.exe('lean')),packages=locks,
                    regenerated=sorted(generated),modules={p.name:sha(p) for p in files},
                    oleans={p.stem:sha(p.with_suffix('.olean')) for p in files})
        assert all(sha(src/n)==h for n,h in report['modules'].items())
        (out/'build.json').write_text(json.dumps(report,indent=2)+'\n')
        log('PASS',len(done),'modules including Statement and Independent')

if __name__=='__main__':
    Build(arguments().parse_args(),new=True).compile()
