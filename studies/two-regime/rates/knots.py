"""Replay a frozen witness with the original Stage 2 evaluator, adding a single scalar after evaluation."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from direct import w,unit,lam,aux,check,F,lo,hi,r,B,g,k,C,D
from retained import v
check(__debug__,'require enabled assertions')
pre1,pre0,h1,h0=[w[key] for key in ('pre_knots_1','pre_knots_0','h_knots_1','h_knots_0')]
tent=tuple(map(F,w['tent']))
tiers=v.PRE_TIERS_DEFAULT
qc=v.geometry(lam,aux)
plans=v.build_stage2_plans(lam,*tent,qc,v.eps_pos,v.eps_neg,*map(F,w['c_chi']),tiers)
u,dst=v.build_cell_endpoints(w['w_ord'],pre0,h0)
s1,s2,s3,diff,_=v.primitives_cells(u,dst)
m1,m0,p1,p0=v.eval_stage2(*plans,pre1,h1,u,diff,s1,s2,s3,lam,lam,tiers)
params=[v.mark_params_at(t,cl) for cl in range(2) for t in (0,v.t_mid,v.T)]
for entry in v.tier_derived(tiers):
    params.extend([entry[5:10],entry[10:15]])
for d,c,a,_,b in params:
    check(0<=d<=F(2,1000) and F(-15,10000)<=c<=0 and 0<=a<=F(1,100) and F(113,100)<=b<=F(6,5),'parameter box')
z1=F(40464,82808)
check(F(488,1000)<z1 and hi-2*z1<F(-3,10) and lo<F(-3,10) and hi>F(2,5),'common support')
# Direct antiderivatives of P for either branch.
def reward(a,b,h):
    return C*k*k*max(0,h)*(b**3-a**3)/3+D*k*h*h*(max(0,b)**2-max(0,a)**2)/2
total=0
for j in range(-600,800):
    l,m=F(j,2000),F(j+1,2000)
    start=max(g*l+lo+F(1,100),F(488,1000)-F(5,6))
    end=min(r,hi+min(0,F(6,5)*l)-F(1,250))
    e=min(r,hi-2*(F(113,100)*l-F(1,250)))
    check(start<0<end and 1+start>r and -2*start>r,'branch')
    x=max(l,min(m,F(0)))
    inc=reward(start,end,-k*x)/2+reward(e,r,2*k*x)/4
    total+=int(inc*10**16)
area=F(total,2000*10**16)
check(area==F(457733159,2*10**18),'area')
bonus=3*area/(4*lam)
def margins(vals,ws):
    return [x-lam*F(y,unit) for x,y in zip(vals,ws,strict=True)]
m=margins(m1,h1)+margins(m0,h0)
p=[y for vs,ws in [(p1,pre1),(p0,pre0)] for vs1,ws1 in zip(vs,ws,strict=True) for y in margins(vs1,ws1)]
for key,z,count in [('marked',m,50),('pre-marked',p,282)]:
    check(len(z)==count and min(z)+bonus>0 and min(z)<0,key)
    print(key,count,'min slack floor in 1e-16 units',int((min(z)+bonus)*10**16),'failures without correction',sum(y<0 for y in z))
print('PASS. Area',area,'uniform addition',bonus)
