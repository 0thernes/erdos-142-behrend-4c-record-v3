"""Replay checked components of the transfer supplement. Requires Python 3.12, Git, Lean 4.35.0."""
import argparse
from pathlib import Path
import hashlib, os, re, subprocess, sys

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--witness',type=Path,required=True)
parser.add_argument('--mathlib',type=Path,required=True,help='Built mathlib checkout at pinned revision')
parser.add_argument('--only',choices=['lean','finite','both'],default='both')
args=parser.parse_args()
if args.only in ('finite','both'):
    subprocess.run([sys.executable,'-B','-I',here/'cancel.py',args.witness.resolve(),'--extra'],check=True)
if args.only in ('lean','both'):
    lib=args.mathlib.resolve()
    pin=subprocess.check_output(['git','--no-optional-locks','-C',lib,'rev-parse','HEAD'],text=True).strip()
    if pin!='56a005855ea17e0b0958f73ec801ae140b0a1679':
        raise ValueError('Wrong Mathlib revision '+pin)
    deps=[lib,*sorted((lib/'.lake/packages').iterdir())]
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(str(p/'.lake/build/lib/lean') for p in deps if p.is_dir()))
    f=here/'Curvature.lean'
    data=f.read_bytes()
    if re.search(rb'\b(sorry|admit|unsafe|native_decide|axiom)\b',data):
        raise ValueError('Unverified source')
    names=re.findall(rb'^theorem (\w+)',data,re.M)
    print('Mathlib',pin,'source SHA-256',hashlib.sha256(data).hexdigest(),flush=True)
    cmd=['lean','+leanprover/lean4:v4.35.0']
    subprocess.run(cmd+['--version'],cwd=here,env=env,check=True)
    out=subprocess.run(cmd+['-j1','-M2500','-DwarningAsError=true',f.name],
                       cwd=here,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(out.stdout.decode('utf8','replace'),flush=True)
    out.check_returncode()
    if f.read_bytes()!=data:raise ValueError('Source changed during replay')
    for name in names:
        dep=re.findall(rb"'SignedTransfer\."+name+rb"' depends on axioms: \[([^]]+)\]",out.stdout)
        if len(dep)!=1 or not set(dep[0].split(b', '))<={b'propext', b'Classical.choice', b'Quot.sound'}:
            raise ValueError(('unexpected dependencies',name,dep))
    print('PASS',len(names),'algebraic implications and their dependencies')
