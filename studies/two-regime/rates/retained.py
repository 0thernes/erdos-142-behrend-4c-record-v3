"""Exact retained-remainder experiment on Zachary J. Lewis's two-regime tower.
The upstream checker remains byte-identical. Only the ordinary right side changes.
The reduction from the infinite construction is a separate mathematical obligation.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib, importlib.util, json, sys, time
p=Path(__file__).resolve().parent
source=p.parent/'transfer/verify.py'
pinhash='84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b'
def ensure(ok,desc):
    if not ok: raise ValueError(desc)
ensure(hashlib.sha256(source.read_bytes()).hexdigest()==pinhash,'unexpected upstream file')
spec=importlib.util.spec_from_file_location('lewis',source)
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
C=Q(385,1000)
D=Q(63,1000)
k,r,n=v.kappa,v.r,v.n
base_rows=v.build_stage1_rows
def gains(lam,aux):
    qc=v.cubic_Q_constants(lam)
    print('Q keys',list(qc),flush=True)
    # Recompute extrema directly from the supplied coefficients.
    al=v.g*r+v.lo-k
    ah=v.g*v.L+v.lo+k
    A=lambda u:v.eval_poly3(qc['q0'],qc['q1_neg'],qc['q2_neg'],qc['q3'],u)
    m3=lambda y:qc['m3_0']+qc['m3_1']*y+qc['m3_2']*y*y
    m4=lambda y:qc['m4_0']+qc['m4_1']*y
    ensure(-Q(1,2)<al<ah<0,'negative A')
    ensure(qc['q2_neg']<0 and qc['q3']>0,'Q concavity')
    ensure(min(qc['m3_1']+2*qc['m3_2']*y for y in (al,ah))>0 and m3(al)>0,'m3')
    worst=min(A(al),A(ah))-k/2*m3(ah)-k**2/4*max(abs(m4(ah)),abs(m4(al)))-k**3/8*abs(qc['m5'])
    ensure(worst>2*lam*C,'cubic gain')
    ensure(-v.sp0>4*lam*D and v.sp1<0,'derivative gain')
    ensure(v.g<0 and v.hi-v.B/2>0 and v.g*v.L+v.lo+k<0,'low intervals')
    ensure(-2*(v.B*v.j_pre_start/n-Q(5,6))>r and -2*(v.g*v.L+v.lo+k)>r,'high upper')
    ensure((v.B-v.g)*(v.hi-r)/(2*v.B)>k,'high active')
    print('polynomial floor',float(worst),'linear budget',float(-v.sp0/(4*lam)),flush=True)
    # Each node uses the infimum estimates for the WHOLE star of adjacent cells.
    # A linear interpolation of the two adjacent lower bounds is valid throughout.
    X=v.L
    gain=[]
    for i in range(v.first_ord+1):
        xl=max(X,X+Q(i-1,n)); xu=min(Q(v.j_pre_start,n),X+Q(i+1,n))
        a=max(v.g*xl+v.lo+k,v.B*xu-Q(5,6))
        t=min(r,v.hi+v.B*xl)
        e=min(r,v.hi-2*v.B*xl)
        left=max(0,-xu); right=max(0,xl)
        ensure(a<0<t and e<=r,'support')
        b=C*k**3*(left*(t**3-a**3)+right*(r**3-e**3))/6
        b+=D*k**3*(left+right)**2*(t**2/4+(r**2-max(e,0)**2)/2)
        gain.append(int(b*v.unit//aux))
    return gain
def improved(lam,aux,*args):
    bonuses=gains(lam,aux)
    den,rows=base_rows(lam,aux,*args)
    ensure(len(rows)==len(bonuses),'row count')
    print('nonzero bonuses',sum(1 for b in bonuses if b),'maximum',max(bonuses),flush=True)
    for i,row in enumerate(rows):
        rows[i]=(*row[:-2],row[-2]+row[-1]*bonuses[i],row[-1])
    return den,rows
def conversion(lam,places=15):
    from math import isqrt
    lo,hi=v.atanh_ln_bounds(1/lam)
    a,b=v.atanh_ln_bounds(Q(2))
    scale=10**places
    low=8*lo/b;high=8*hi/a
    d=isqrt(int(low*scale**2))
    ensure(d*d < low*scale**2 < high*scale**2 < (d+1)**2,'square roots')
    return [str(Q(d,scale)),str(Q(d+1,scale))]
if __name__=='__main__':
    target=int(sys.argv[1])
    lam=Q(target,10**12)
    aux=lam+Q(82,10**12)
    name='test-'+str(target)
    ensure(lam>v.lam and lam<Q(581,1000),'target')
    print('trial',target,conversion(lam),flush=True)
    v.build_stage1_rows=improved
    record=v.build_and_verify(lam_v=lam,aux_v=aux,dump_witness_path=str(p/(name+'.json')),verbose=True)
    keys=['floor_1e12_G_hat_T','min_mark_ratio','min_pre_ratio','witness_sha256']
    output={a:record[a] for a in keys if a in record}
    output.update(benchmark=str(v.lam),rate=str(lam),aux=str(aux),conversion=conversion(lam),C=str(C),D=str(D),source_hash=pinhash)
    (p/(name+'-result.json')).write_text(json.dumps(output,indent=2)+'\n')
    print('EXACT MODIFIED ROW PASS',output)
