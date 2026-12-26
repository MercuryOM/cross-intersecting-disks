"""Verify a release manifest or reproduce the finite checks in a fresh directory."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

if not __debug__ or sys.version_info < (3,11):
    raise SystemExit("Use Python >= 3.11 with assertions enabled.")
root=Path(__file__).resolve().parent

def manifest():
    files={}
    for line in (root/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
        h,n=line.split('  ',1)
        p=(root/n).resolve(strict=True)
        assert p.is_relative_to(root) and p not in files and p.is_file(),n
        assert hashlib.sha256(p.read_bytes()).hexdigest()==h,n
        files[p]=h
    assert len(files)>70
    print('PASS manifest',len(files),'listed files',flush=True)

def finite(path):
    out=path.resolve()
    out.mkdir(parents=True,exist_ok=False)
    (out/'logs').mkdir()
    for n in ['direct.txt','faces.txt','lower.txt']:
        shutil.copyfile(root/n,out/n)
    for p in (root/'lean').glob('Batch*.lean'):
        shutil.copyfile(p,out/p.name)
    assert len(list(out.glob('Batch*.lean')))==12
    for name in ['verify_four','cross_check','controls','lower_weights','lower','poly4','arrangement']:
        extra=name in ('poly4','arrangement')
        source=(root/'audit' if extra else root)/(name+'.py')
        shutil.copyfile(source,out/source.name)
        cmd=[sys.executable,'-B','-X','utf8',source.name]+(['.'] if extra else [])
        with (out/(name+'.log')).open('wb') as f:
            subprocess.run(cmd,cwd=out,stdout=f,check=True)
        if name=='lower_weights':
            weights=out/'logs/weights.tsv'
            assert weights.read_bytes().replace(b'\r\n',b'\n')==(root/'logs/weights.tsv').read_bytes().replace(b'\r\n',b'\n')
            shutil.copyfile(weights,out/'weights.tsv')
        result=(out/(name+'.log')).read_text(encoding='utf8')
        ref={'lower_weights':'weights'}.get(name,name)
        if not extra:
            assert result.splitlines()==(root/'logs'/(ref+'.txt')).read_text(encoding='utf8').splitlines(),name
        print(name,result.rstrip(),sep='\n',flush=True)
    print('PASS finite checks',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['hash','finite'])
    parser.add_argument('work',nargs='?',type=Path)
    args=parser.parse_args()
    if args.mode=='hash':
        manifest()
    elif args.work:
        finite(args.work)
    else:
        parser.error('finite requires a new output directory')
