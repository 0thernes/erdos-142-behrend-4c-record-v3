"""Independent exact replay in plateau coordinates. Standard library, Python 3.12.
Pin the original witness, then integrate the single moving lower endpoint row
and the two fixed-z upper tails. See the accompanying proof for derivations.
"""
from pathlib import Path
import json, hashlib, argparse
from fractions import Fraction as F
from math import floor, ceil


def require(p, label):
    if not p:
        raise ArithmeticError(label)


def verify(path, extra):
    raw=path.read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    require(sha=='273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc','input digest')
    print('Witness',sha,flush=True)
    d=json.loads(raw)
    n=73728; step=37; unit=37000000000000000
    k=F(7,1000); lam=F(580518449,10**9); aux=lam+F(8,10**10)
    a=F(4608,6793); B=F(2048,1725); g=B-2*a; r=1/(4*a); beta=2*a
    T=F(37,3450); d0=F(27,12500); c0=-F(9,20000)
    j=F(1,3); b=2*j; o=F(1,2); s0=o/B
    eps=F(28,10**6); c=F(21656,10**5); cp=F(4115,10000); cm=F(4046,10000)
    m0=F(10855,10000); m1=-F(4335,10000); m2=-F(19735,10000)
    l0=F(267574,10**6); l1=-F(151780,10**6)
    knots=d['h_knots']; W=d['w_ord']
    require(len(W)==67915 and len(knots)==19 and knots[-1]==unit,'size')
    require(s0==F(len(W)-1,n)-o and n*T==B*18*step and n*r==27172,'aligned grid')
    x0=lambda i:F(i,n)-o
    base=lambda x:g*x-j
    M=lambda x:m0+m1*x+m2*x*x
    Mp=lambda x:m1+2*m2*x
    L=lambda x:l0+l1*x
    def Q(x,pos):
        return (M(base(x)) + (k*Mp(base(x))/3 if pos else 0) + k*l1*min(x,0))/(4*lam)
    # W on original cells, linear interpolation of marked values to the right,
    # slope zero at the plateau. Each entry is a pair of endpoint numerators.
    seg=list(zip(W,W[1:]))
    for p,q in zip(knots,knots[1:]):
        slope,rem=divmod(q-p,step)
        require(rem==0 and 0<=18*(q-p)*64*T.denominator<=unit*T.numerator, 'mark slope')
        seg.extend((p+i*slope,p+(i+1)*slope) for i in range(step))
    stop=x0(len(seg))
    require(stop==(o+T)/B and stop<F(44,100),'plateau start')
    require(min(W+knots)*20>=3*unit and max(W+knots)<=unit,'range')
    require(5*min(W[3*n//4:]+knots)>=4*unit,'high values')
    require(0<=25000*(knots[0]-W[-1])<=unit,'upward jump')
    require(100*n*max(abs(v-u) for u,v in seg)<=108*unit,'global cell slopes')
    def at(x):
        i=floor((x+o)*n)
        if x==s0: return F(W[-1],unit)
        if x>=stop: return F(1)
        p,q=seg[i]
        return (p+(q-p)*(x-x0(i))*n)/unit
    def slope(i):
        return F(n*(W[i+1]-W[i]),unit)
    def hits(u,v):
        return range(floor(n*(u+o)),ceil(n*(v+o)))
    for i in hits(-F(42,100),-F(24,100)):
        require(F(9,10)<=slope(i) and 100*W[i+1]<=41*unit,('negative band',i))
    Ar=base(r); lo=Ar-k; hi=base(-o)+k
    for i in hits(lo,hi):
        require(Mp(x0(i+1))>0 and slope(i)<=M(x0(i)),('slope envelope',i))
    S=lambda x:(at(base(x))+k*x*L(base(x)))/(2*lam)
    def split(u,v):
        return [u,v]+[(x0(i)+j)/g for i in range(ceil(n*(base(v)+o)),floor(n*(base(u)+o))+1)]
    sag=abs(k*l1*g)/(8*lam*(g*n)**2)
    res=max(abs(S(x)-L(x)) for x in split(lo,hi))+sag
    # Q_+ is concave piecewise quadratic. Test its vertex and both endpoints.
    vtx=-(g*Mp(-j)+2*m2*g*k/3+k*l1)/(2*m2*g*g)
    Qmax=max(Q(x,True) for x in (lo,hi,max(lo,min(vtx,hi))))
    cub=Qmax/(2*lam)
    require(0<cub<o and res+eps*k*abs(lo)+cub*k*k*lo*lo<=2*lam*eps,'corrected proxy')
    chi=max(S(x) for x in split(Ar-k,Ar+k))+sag
    require(at(Ar)+k*(r+k/beta)*chi<=2*lam*c,'chi constant')
    require(max(slope(i) for i in hits(Ar,Ar+k))<=4*lam*cp,'chi right')
    require(min(slope(i) for i in hits(Ar-k,Ar))>=4*lam*cm,'chi left')
    require(S(r)+eps*k*r<=c and Q(r,True)<=cp,'jump sign')
    xd=(b-r)/(2*B); hd=2*k*xd
    jump=B*hd*(c-S(r)+(cp-Q(r,True))*hd)/2
    require(jump<=F(1,10**6),'high jump bound')
    xU=(s0-b)/B
    require(floor(n*(xU+o))!=floor(n*(xd+o)), 'jump separation')
    for point,lb in [(xd,F(3,4)),(xU,F(2,5))]:
        idx=floor(n*(point+o))
        require(min(W[idx],W[idx+1])>=unit*lb,'chord weights')
    print('PASS negative band, slopes, proxy, signed losses and jumps',flush=True)
    # Iterated integrals P0,P1,P2 of W. Prefix numerators in factorial units.
    P=[(0,0,0)]
    for u,v in seg:
        p,q,h=P[-1]
        P.append((p+u+v,q+3*p+2*u+v,h+4*q+6*p+3*u+v))
    def primitive(x,order=0):
        require(x>=-o,('primitive underflow',x))
        i=min(len(seg),floor(n*(x+o))); z=n*(x+o)-i
        u,v=(unit,unit) if i==len(seg) else seg[i]
        p,q,h=P[i]
        if order==0: return (p+z*(2*u+z*(v-u)))/(2*n*unit)
        if order==1: return (q+z*(3*p+z*(3*u+z*(v-u))))/(6*n*n*unit)
        return (h+z*(4*q+z*(6*p+z*(4*u+z*(v-u)))))/(24*n**3*unit)
    # As a function of s, the polynomial part of the h-loss is integrated from
    # 0 to min(s,r). Delta primitives separately cover the positive/negative
    # localized tail. Their arbitrary lower constants cancel in the row.
    def intloss(s,h):
        if not h:return F(0)
        v=min(s,r)
        y0=base(0); y1=base(v)
        qv=v*(M(y0)+M((y0+y1)/2)*4+M(y1))/6
        if h>0:qv+=v*k*Mp((y0+y1)/2)/3
        qv+=k*l1*min(v,0)**2/2
        loss=h*k*v*v*(L(y0)/2+l1*g*v/3)/(2*lam)+qv*h*h/(4*lam)
        loss+=eps*k*abs(h)*v*abs(v)/2
        if h<0:loss+=cub*k*k*(-h)*v**3/3
        sign=1 if h>0 else -1
        u=min(abs(h)/beta,max(F(0),sign*(s-r)))
        if u:
            def corr(t):
                return (c+(cp if sign>0 else -cm)*(abs(h)+(B+g)*t))*(abs(h)-beta*t)
            loss+=sign*u*(corr(F(0))+4*corr(u/2)+corr(u))/6
        return loss

    def edges(x,z,h):
        return max(base(x)+h,z-o-j),b+z,b-2*z
    # R = 1/2 (P(U)-P(A)) + 1/4(P(1)-P(E)+E-1) plus memory terms.
    # Only the memory primitive involving W needs non-polynomial quadrature.
    def poly(x,z,h):
        A,U,E=edges(x,z,h)
        return (2*(intloss(A,-k*x)-intloss(U,-k*x))
                + intloss(E,2*k*x)-intloss(F(1),2*k*x))/4
    def mem(s):return primitive(base(min(r,s)))
    def row(x):
        A,U,E=edges(x,B*x,F(0))
        p=(2*(primitive(U)-primitive(A))+primitive(F(1))-primitive(E)+E-1)/4
        p+=k*x*(mem(U)-mem(A)+mem(E)-mem(r))/(4*lam*g)
        return p+poly(x,B*x,F(0))
    best=None
    for i,v in enumerate(W):
        margin=row(x0(i))-aux*F(v,unit)
        require(margin>=0,('ordinary',i,margin))
        if best is None or margin<best[0]:best=margin,i
    print('PASS',len(W),'ordinary rows, minimum scaled slack floor(10^18 slack)',floor(best[0]*10**18),'at',best[1],flush=True)
    def area(u,v):
        if u==v:return primitive(u)
        return (primitive(v,1)-primitive(u,1))/(v-u)
    def moment(a,b,u,v):
        y=base(min(u,r)); z=base(min(v,r))
        if y==z:return (a+b)*primitive(y)/2
        return ((b*primitive(z,1)-a*primitive(y,1))/(z-y)
                -(b-a)*(primitive(z,2)-primitive(y,2))/(z-y)**2)
    def mark(t,sig):
        delta=d0*(1-t/T); H=2*sig*c0*(1-t/T)
        C=B*(1-3*t)-6*delta; u=2*sig*delta
        sp=(o+u)/C
        pts={-j,sp}
        for x in (F(0),(o+u+H)/(C-g),(b+2*u)/(2*C),
                  (r-b+u)/C,(r-b+u)/(C+k/beta),
                  (b-r+2*u)/(2*C),(b-r+2*u)/(2*(C+k/beta))):
            if -j<x<sp:pts.add(x)
        xs=sorted(pts)
        total=F(0)
        for left,right in zip(xs,xs[1:]):
            A0,U0,E0=edges(left,C*left-u,H)
            A1,U1,E1=edges(right,C*right-u,H)
            val=(2*(area(U0,U1)-area(A0,A1))+primitive(F(1))-area(E0,E1)+(E0+E1)/2-1)/4
            val+=k*(moment(left,right,U0,U1)-moment(left,right,A0,A1)+moment(left,right,E0,E1)
                    -moment(left,right,r,r))/(4*lam*g)
            # Closed degree-5 quadrature. Optional independent seven-point test.
            def avg(q,weights):
                vals=[left+(right-left)*i/q for i in range(q+1)]
                return sum(w*poly(x,C*x-u,H) for w,x in zip(weights,vals))/sum(weights)
            integral=avg(4,[7,32,12,32,7])
            if extra:
                require(integral==avg(6,[41,216,27,272,27,216,41]),'degree check')
            total+=(right-left)*(val+integral)
        Hmass=sum(p+q for p,q in zip(knots,knots[1:]))*T/(36*unit)
        return total/lam + b-sp+(Hmass-T)/C
    best=None
    for i,h in enumerate(knots):
        t=i*T/18
        G=mark(t,1)/2+mark(t,-2)/4
        gap=G-lam*F(h,unit)
        require(gap>0,('mark',i,gap))
        if best is None or gap<best[0]:best=gap,i
    require(floor(G*10**12)==580518449349,'endpoint regression')
    print('PASS 19 mark knots, minimum scaled slack floor(10^18 slack)',floor(best[0]*10**18),'at',best[1])
    def logs(x):
        z=(x-1)/(x+1)
        low=2*sum(z**i/i for i in range(1,49,2))
        return low,low+2*z**49/(49*(1-z*z))
    require(8*logs(1/lam)[1]/logs(F(2))[0] < F(2505332198192,10**12)**2,'base 2 conversion')
    require(8*logs(1/lam)[1]<F(2085825874087,10**12)**2,'natural conversion')
    print('PASS exact logarithmic conversions')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('witness',type=Path)
    p.add_argument('--extra',action='store_true',help='also check every polynomial integral with a 7-point rule')
    opt=p.parse_args()
    verify(opt.witness,opt.extra)
