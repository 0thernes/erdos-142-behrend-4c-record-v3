"""Both classes of parent get a lower bound for the added child integral."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from retained import *
from bisect import bisect_right

def make_profile():
    z1=Q(v.j_pre_start,2*v.j1)
    lo=Q(-3,10); hi=Q(2,5)
    ensure(Q(6,5)*hi+Q(8,1000)<z1,'all z below first tier')
    ensure(v.hi-2*z1<lo and -Q(1,3)<lo and z1+Q(1,6)>hi,'common interval')
    for dv,ce,al in [(v.dm_def,v.cem_def,v.am_def),(v.d0_0_def,v.ce0_0_def,v.a0_0_def),(v.d0_1_def,v.ce0_1_def,v.a0_1_def),(0,0,v.aT_def)]+[t[i:i+3] for t in v.PRE_TIERS_DEFAULT for i in (2,5)]:
        ensure(0<=dv<=Q(2,1000) and -Q(15,10000)<=ce<=0 and 0<=al<=Q(1,100),'parameter box')
    start=lo
    freq=2000
    vals=[]; sums=[Q(0)]
    for i in range(int((hi-lo)*freq)):
        xl=lo+Q(i,freq);xu=xl+Q(1,freq)
        a=max(v.g*xl+v.lo+Q(1,100),Q(488,1000)-Q(5,6))
        t=min(r,v.hi+min(0,Q(6,5)*xl)-Q(4,1000))
        e=min(r,v.hi-2*(Q(113,100)*xl-Q(4,1000)))
        left=max(0,-xu); right=max(0,xl)
        ensure(a<0<t and e<=r and -2*a>r and 1+a>r,'uniform support')
        b=C*k**3*(left*(t**3-a**3)+right*(r**3-e**3))/6
        b+=D*k**3*(left+right)**2*(t**2/4+(r**2-max(e,0)**2)/2)
        quant=Q(int(b*10**16),10**16)
        vals.append(quant)
        sums.append(sums[-1]+quant/freq)
    def prim(x):
        if x<=lo:return 0
        if x>=hi:return sums[-1]
        i=int((x-lo)*freq)
        return sums[i]+vals[i]*(x-lo-Q(i,freq))
    print('common stage two integral',sums[-1],float(sums[-1]),flush=True)
    return prim
orig=v.precompute_subinterval
def adjust(prim):
    def plan(*args,**kwargs):
        row=orig(*args,**kwargs)
        return (*row[:-1],row[-1]+prim(row[1])-prim(row[0]))
    return plan
def run(target):
    name='joint-'+str(target)
    lam=Q(target,10**12); aux=lam+Q(82,10**12)
    ensure(lam>v.lam and lam<Q(581,1000),'target')
    v.build_stage1_rows=improved
    v.precompute_subinterval=adjust(make_profile())
    print('trial',target,conversion(lam),flush=True)
    try:
        record=v.build_and_verify(lam_v=lam,aux_v=aux,dump_witness_path=str(p/(name+'.json')),verbose=True)
    except AssertionError as exc:
        tb=exc.__traceback__
        while tb:
            loc=tb.tb_frame.f_locals
            if 'mark_ratios' in loc:
                print('mark slack',[(i,float(z-1)) for i,z in enumerate(loc['mark_ratios']) if z<=1])
            tb=tb.tb_next
        raise
    keys=['floor_1e12_G_hat_T','min_mark_ratio','min_pre_ratio','witness_sha256']
    output={a:record[a] for a in keys}
    output.update(benchmark=str(v.lam),rate=str(lam),aux=str(aux),conversion=conversion(lam),C=str(C),D=str(D),source_hash=pinhash)
    (p/(name+'-result.json')).write_text(json.dumps(output,indent=2)+'\n')
    print('EXACT JOINT ROW PASS',output)
if __name__=='__main__':run(int(sys.argv[1]))
