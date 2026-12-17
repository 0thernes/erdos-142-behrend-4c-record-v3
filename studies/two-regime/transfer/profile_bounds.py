"""Verify profile envelope inputs against the unmodified pinned Lewis dump."""
from pathlib import Path
import sys, json, hashlib
from math import ceil, floor
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from certificate import Q, B, g, lam, r, z1, k, N, L, R, require, parameters
parameters()
path = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parent/'rates'/'lewis.json'
raw = path.read_bytes()
require(hashlib.sha256(raw).hexdigest()=='911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b','baseline witness digest')
w = json.loads(raw)
require((w['n'],w['j0'],w['j1'],Q(w['kappa']),Q(w['lam']))==(N,36217,41404,k,lam),'baseline parameters')
require(w['j_pre_start']*B/N==z1,'threshold')
V = list(map(Q,w['tent']))
T = B*w['pieces']*w['step']/N
mid = B*w['tent_k']*w['step']/N
boxes=[]
for t,(delta,ce,alpha) in [(0,V[:3]),(0,V[3:6]),(mid,V[6:9]),(T,[0,0,V[9]])]:
    boxes.append((B*(1-3*t)-6*delta,delta,ce,alpha))
for start,end,*pars in w['pre_tiers']:
    m=1/(Q(5,6)-B*start/N)
    for i in (0,3):
        delta,ce,alpha=map(Q,pars[i:i+3])
        boxes.append((B-2*m*delta,delta,ce,alpha))
require(len(boxes)==98,'vertices')
for b,delta,ce,alpha in boxes:
    require(Q('1.13')<=b<=B and 0<=delta<=Q('.002') and abs(ce)<=Q('.001479')
            and 0<=alpha<=Q('.00937'),'parameter bounds')
require(4*Q('.001479')+R*Q('.00937')<Q('.014'),'nonordinary memory')
unit = w['unit']
for t in (0,1):
    require(max(w['h_knots_'+str(t)])<=unit and
            max(max(block) for block in w['pre_knots_'+str(t)])<=unit,'profile bound')
require(max(w['w_ord'])<=unit,'ordinary bound')
a,b=g*r-Q(1,3),g*L-Q(1,3)
lo=floor((a-L)*N)
hi=ceil((b-L)*N)
require(0<=lo<hi<len(w['w_ord']) and L<a<b<0,'W(A) range')
m=max(abs(v) for v in w['w_ord'][lo:hi+1])
j0,j1,j2=map(Q,w['S_quad'])
require([j0,j1,j2]==[Q('.268387'),Q('-.146711'),Q('.008579')],'proxy')
require(abs(j0)+abs(j1)/2+abs(j2)/4<1 and Q(m,unit)+k/2<lam,'S bound')
b0,b1,b2,b3=map(Q,w['M_cubic'])
require([b0,b1,b2,b3]==[Q('1.08931'),Q('-.42756'),Q('-2.05154'),Q('-.16990')],'M')
require(b0-abs(b1)/2-abs(b2)/4-abs(b3)/8>0,'Q nonnegative')
require(abs(b1)+abs(b2)+3*abs(b3)/4<12*lam and 2*abs(b2)+3*abs(b3)<48*lam
        and abs(b3)<40*lam,'moments')
c0,c1,d0,d1=map(Q,w['c_chi'])
require(min(c0,c1,d1)>0 and d0>d1*(k+(B+g)*k/(B-g)) and B+g>0,'triangle signs')
require(min(Q(w['eps_pos']),Q(w['eps_neg']))>0 and w['w_ord'][N//2]>0,'eps and root')
print('PASS baseline envelope. 98 coefficient vertices, |h| < .014, |S| < .5, moments < 1, root positive.')
