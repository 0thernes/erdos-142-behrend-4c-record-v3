"""Check the two zero-offset branch itineraries and the common-tail identity."""
from fractions import Fraction as Q

def require(t):
    if not t:
        raise ValueError("failed rational check")

def F(x):
    return (Q(1,2)-2*x) % 1

def check(s):
    r=(Q(1,2)-s)/2
    P=(Q(1,8),Q(1,4),s)
    M=(Q(23,32),Q(7,16),(s+r)/2)
    R=(Q(5,16),Q(5,8),r)
    require(tuple(x+y-2*z for x,y,z in zip(P,R,M))==(-1,0,0))
    require(0<P[0]<Q(1,4)<R[0]<Q(1,2)<M[0]<Q(3,4))
    require(0<P[1]<Q(23,48))
    # Critical b = (sqrt(2)-1)/4. Compare by squaring strictly positive sides.
    require((4*P[1]+1)**2>2 and P[1]<Q(1,2))
    require(F(M[1])==R[1] and Q(1,2)<R[1]<Q(3,4))
    require(P[2]==F(F(M[2]))==F(R[2])==s)

if __name__=='__main__':
    tails={Q(j,n) for n in range(1,129) for j in range(n)}
    for s in tails:
        check(s)
    print(len(tails),"rational suffix representatives passed for each of two realizations.")
    print("The universal coordinate identities are in Reset.lean.")
