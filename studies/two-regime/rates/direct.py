"""Independent exact ordinary rows. No import of the builder or Lewis's checker."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from json import loads
import sys
def check(b,msg):
    if not b: raise ValueError(msg)
root=Path(__file__).resolve().parent
raw=(root/'joint-580518528000.json').read_bytes()
check(sha256(raw).hexdigest()=='f45542856edb5b41a26c17e0a19561f960d56cfccbb5012b5dc31bd746afc105','digest')
w=loads(raw)
unit=37*10**15
n=98304
lam=F(580518528,10**9)
aux=lam+F(82,10**12)
check((F(w['lam']),F(w['aux']),w['unit'])==(lam,aux,unit),'input')
r=F(36217,n)
B=F(n,82808)
beta=1/(2*r)
g=B-beta
L=F(-1,2)
lo=F(-1,3)
hi=F(2,3)
k=F(743,100000)
C,D=F(77,200),F(63,1000)
cells=[]
areas=[0]
def append(nodes,size):
    for a,b in zip(nodes,nodes[1:]):
        d,rest=divmod(b-a,size)
        check(not rest,'nonintegral cell')
        for z in range(size):
            cells.append((a,d))
            areas.append(areas[-1]+2*a+d)
            a+=d
append(w['w_ord'],1)
for block in w['pre_knots_0']:append(block,10)
append(w['h_knots_0'],37)
check(len(cells)==n//2+41404+888,'plateau')
append([unit,unit],131072-len(cells))
def W(x):
    i,z=divmod((x-L)*n,1)
    check(0<=i<=131072 and (i<131072 or not z),'support')
    a,d=cells[i] if i<131072 else (0,0)
    return (areas[i]+z*(2*a+z*d))/(2*n*unit)
def A(x):return g*x+lo
b0,b1,b2,b3=map(F,w['M_cubic'])
j0,j1,j2=map(F,w['S_quad'])
def M(u):return b0+u*(b1+u*(b2+u*b3))
def Mp(u):return b1+u*(2*b2+3*b3*u)
def p(u):return j0+u*(j1+j2*u)
def dp(u):return j1+2*j2*u
def q(x):return (M(A(x))+k*min(0,x)*dp(A(x)))/(4*lam)
def m3(x):return Mp(A(x))/(12*lam)
def m4(x):return (2*b2+6*b3*A(x))/(48*lam)
m5=b3/(40*lam)
low,high=A(r)-k,A(L)+k
check(L<low<high<0 and g<0 and j2>0 and b3<0 and 2*b2+6*b3*A(low)<0,'concavity')
check(Mp(A(low))>0 and dp(A(low))+low*2*j2*g<0,'monotonicity')
cub=(q(low)+max(k*m3(high)/2,k**3*r**3*abs(m5)))/(2*lam)
check(min(q(low),q(high))-k*m3(high)/2-k**2*max(abs(m4(low)),abs(m4(high)))/4-k**3*abs(m5)/8>2*lam*C,'price C')
check(-dp(lo)>4*lam*D,'price D')
ep,en=map(F,(w['eps_pos'],w['eps_neg']))
c0,c1,d0,d1=map(F,w['c_chi'])
# Simpson integrates the cubic terms exactly, splitting at the sign change.
def simp(f,l,u):return (u-l)*(f(l)+4*f((l+u)/2)+f(u))/6
def moments(x):
    return (k*x*p(A(x))/(2*lam),q(x),m3(x),m4(x),m5,abs(x),x*x)
def coef(l,u):
    if l<0<u:return [a+b for a,b in zip(coef(l,F(0)),coef(F(0),u))]
    return [(u-l)*(a+4*b+c)/6 for a,b,c in zip(moments(l),moments((l+u)/2),moments(u))]
def integral(l,u,h):
    if u<=l:return F(0)
    ans=W(u)-W(l)
    end=min(u,r)
    if l<end and h:
        s,y,t,v,m,a,b=coef(l,end)
        s+=(W(A(end))-W(A(l)))/(2*lam*g)
        ans-=h*(s+h*(y+h*(t+h*(v+h*m))))
        ans-=abs(h)*k*(ep*a if h>0 else en*a+cub*k*b)
    if h:
        t=abs(h)
        left,right=(l-r,u-r) if h>0 else (r-u,r-l)
        left,right=max(F(0),left),min(t/beta,right)
        if left<right:
            base,slope=(c0,c1) if h>0 else (d0,-d1)
            ans-=simp(lambda x:(base+slope*(t+(B+g)*x))*(t-beta*x),left,right)
    return ans
def bonus(l,u):
    a=max(A(l)+k,B*u-F(5,6)); top=min(r,hi+B*l)
    e=min(r,hi-2*B*l)
    check(a<0<top and -2*a>r and 1+a>r,'star')
    left=max(0,-u);right=max(0,l)
    one=C*(left*(top**3-a**3)+right*(r**3-e**3))/6
    two=D*(left+right)**2*(top**2/4+(r**2-max(0,e)**2)/2)
    return (k**3*(one+two)*unit//aux)*aux/unit
def row(i):
    x=L+F(i,n);z=B*x
    a=max(A(x),z-F(5,6));u=min(a+1,z+hi)
    end=-2*a;start=min(end,hi-2*z)
    orig=integral(a,u,-k*x)/2+integral(start,end,2*k*x)/4
    paid=bonus(max(L,x-F(1,n)),min(F(40464,n),x+F(1,n)))
    delta=orig-aux*w['w_ord'][i]/unit
    return delta,delta+paid
if __name__=='__main__':
    full=len(sys.argv)==1
    ids=range(89617) if full else [0,1,5000,49151,49152,49153,55000,80000,85000,89616]
    worst=1;fails=0
    for i in ids:
        b,c=row(i)
        check(c>=0,('failed row',i,float(b),float(c)))
        fails+=b<0
        if c<worst:worst,which=c,i
        if i%10000==0:print(i,float(c),flush=True)
    check(fails>0,'negative control')
    print('PASS',len(ids),'ordinary rows. Minimum margin',which,str(worst),float(worst))
    print('Negative control. Removing the bonus fails on',fails,'rows.')
