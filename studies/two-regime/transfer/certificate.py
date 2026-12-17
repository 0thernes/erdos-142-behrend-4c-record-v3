"""Exact finite gain certificate, conditional on Lewis's base profile inequalities.
All inputs and outputs are rational. A proof of the reduction accompanies this file.
Run python -I -B certificate.py. No network, third-party modules or upstream code.
"""
from fractions import Fraction as Q
from math import floor, ceil
from itertools import accumulate
from pathlib import Path
import json, sys, hashlib

N=98304
B=Q(N,82808)
r=Q(36217,N)
g=B-1/(2*r)
z1=B*Q(40464,N)
k=Q(743,100000)
lam=Q(58051852769,10**11)
C=Q(385,1000)
D=Q(63,1000)
G=192
J=G*4//3
S=10**21
eta=Q(25,10**11)
target=lam+eta
L=Q(-1,2)
R=Q(5,6)

def require(cond, msg):
    if not cond: raise ValueError(msg)

def parameters():
    require(4*Q(1479,10**6)+Q(937,10**5)*R<Q(14,1000),'nonordinary memory')
    require(0<r<Q(40464,N) and k<r*(B-g) and z1<Q(1,2),'critical windows')
    require(g*(Q(1,2)-Q(8,1000))/B+Q(14,1000)<0,'full window')
    require(g<0 and Q(113,100)-g>=Q(129,100) and B-g<Q(136,100),'bounds on b-g')
    require(0<k<Q(14,1000) and Q(1,3)-Q(14,1000)+g*Q(1,2)>0,'containment')
    require(Q(8,1000)<z1 and Q(105,100)/(2*lam)<Q(91,100),'volume bound')
    require(Q(105,100)*3/(4*lam)<Q(136,100),'second-stage bound')
    require(1+k/2+k**3+k**4+k**5+(C+D)*k**3<Q(105,100),'ordinary bound')
    require(Q(146711,10**6)+2*Q(8579,10**6)/3>4*lam*D,'positive slope gain')
    # Coarse estimates from the actual polynomials, independent of nodal data.
    b0,b1,b2,b3=[Q(v,10**5) for v in [108931,-42756,-205154,-16990]]
    def M(x):return b0+x*(b1+x*(b2+x*b3))
    def Mp(x):return b1+x*(2*b2+3*x*b3)
    def Mpp(x):return 2*b2+6*b3*x
    lo=g*r-Q(1,3)-k
    hi=g*L-Q(1,3)+k
    require(L<lo<hi<0,'A region')
    l,h=g*hi-Q(1,3),g*lo-Q(1,3)
    require(lo<l<h<hi and Mpp(lo)<0 and Mp(hi)>0,'monotone M')
    require(M(l)/(4*lam)>Q(449,1000),'Q lower')
    require(Mp(l)/(12*lam)<Q(11,100) and -Mpp(h)/(48*lam)<Q(15,100) and -b3/(40*lam)<Q(1,100),'high moments')
    require(Q(449,1000)-k*Q(11,200)-k**2*Q(15,400)-k**3*Q(1,800)>2*lam*C,'child polynomial gain')

def bounds(x,y,ordinary):
    # A universal lower rectangle for all outgoing child variables.
    if ordinary:
        zl,zu,H=B*x,B*y,k
    else:
        zl=min(B*x,Q(113,100)*x)-Q(4,1000)
        zu=max(B*y,Q(113,100)*y)+Q(8,1000)
        H=Q(14,1000)
    a=max(g*x+H,min(zu-Q(1,2),0))-Q(1,3)
    al=max(g*y-H,min(zl-Q(1,2),0))-Q(1,3)
    b=min(al+1,zl+Q(2,3))
    c=Q(2,3)-2*min(zl,Q(1,2))
    d=-2*a
    require(L<=a<=b<=R and d<=R and c>=L,'contained rows')
    t=1 if zu<z1 else (0 if zl>=z1 else 2)
    def bonus(i,j,m):
        j=min(r,j)
        if j<=i:return Q(0)
        u,v=m*x,m*y
        sq=0 if u*v<=0 else min(u*u,v*v)
        return k**3*(C*max(0,min(u,v))*(j**3-i**3)/3+D*sq*(max(j,0)**2-max(i,0)**2)/2)
    P=bonus(a,b,-1)/2+bonus(c,d,2)/4 if t==1 else Q(0)
    U=Q(105,100) if ordinary else Q(136,100)
    if t==0: U=Q(1)
    if t==1:
        shift=(B-g)*y+k if ordinary else (max((Q(113,100)-g)*y,(B-g)*y)+Q(22,1000))
        U=min(U,(1+shift)*Q(105,100)/(2*lam))
    require(U>0 and P>=0,'positive envelope')
    return t,a,b,c,d,P,U

def rows():
    return [bounds(L+Q(j,G),L+Q(j+1,G),ordinary) for ordinary in (False,True) for j in range(J)]

def lattice(pos):
    return (pos-L)*G

def generation(rs):
    F=10**10
    def mark(x):return max(0,min(F*J,x))
    q=eta+Q(1,10**12)
    spec=[(t,mark(ceil(lattice(a)*F)),mark(floor(lattice(b)*F)),mark(ceil(lattice(c)*F)),mark(floor(lattice(d)*F)),floor((P-q*U)*S)) for t,a,b,c,d,P,U in rs]
    den=4*G*F
    y=[0]*(2*J)
    for _ in range(450):
        values=[y[:J],y[J:],list(map(min,y[:J],y[J:]))]
        prim=[list(accumulate(v,initial=0)) for v in values]
        def at(t,i):
            j,w=divmod(i,F)
            return prim[t][j]*F+(w*values[t][j] if w else 0)
        def integ(t,i,j):return at(t,j)-at(t,i) if j>i else 0
        y=[((2*integ(t,a,b)+integ(t,c,d)+z*den)*target.denominator)//(den*target.numerator) for t,a,b,c,d,z in spec]
    return y

def verify(y,rs):
    require(len(y)==2*J and all(type(i) is int and i>=0 for i in y),'nonnegative exact coefficients')
    gaps=[]
    for value,(t,a,b,c,d,P,U) in zip(y,rs):
        def integral(i,j):
            lo,hi=lattice(i),lattice(j)
            res=Q(0)
            if hi<=lo:return res
            for m in range(floor(lo),ceil(hi)):
                v=min(y[m],y[m+J]) if t==2 else y[m+t*J]
                res+=(min(hi,m+1)-max(lo,m))*v
            return res/(G*S)
        gap=P+integral(a,b)/2+integral(c,d)/4-target*Q(value,S)-eta*U
        gaps.append(gap)
    require(min(gaps)>0,'advance inequality')
    return min(gaps)

def logs(x):
    u=(x-1)/(x+1)
    w=2*sum(u**i/i for i in range(1,50,2))
    return w,w+2*u**51/(51*(1-u*u))

def main():
    parameters()
    rs=rows()
    path=Path(__file__).with_name('gain.json')
    if '--generate' in sys.argv:
        y=generation(rs)
        path.write_bytes((json.dumps(y,separators=(',',':'))+'\n').encode())
    y=json.loads(path.read_bytes())
    gap=verify(y,rs)
    u=8*logs(1/target)[1]/logs(Q(2))[0]
    l=8*logs(1/target)[0]/logs(Q(2))[1]
    require(Q(2505331884971359,10**15)**2<l<u<Q(2505331884971360,10**15)**2,'coefficient')
    require(max(y)<S//100 and gap>Q(306338,10**18),'size and residual')
    print('lambda',target,'gain',eta,'bins',len(y),'scale',S)
    print('min Y numerator',min(y),'max Y numerator',max(y),'slack floor 1e-18',floor(10**18*gap))
    print('rate bound bracket 2.505331884971359 < sqrt(8 log_2(1/target)) < 2.505331884971360')
    print('C_4c < 2.505331885 conditional on the analytic assumptions')
    print('gain.json SHA256',hashlib.sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':main()
