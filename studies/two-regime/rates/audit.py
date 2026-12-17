"""Check the joint receipt and independently enclose both coefficient conversions."""
from fractions import Fraction as Q
from pathlib import Path
import json, hashlib
root=Path(__file__).resolve().parent
name='joint-580518528000'
j=json.loads((root/(name+'-result.json')).read_bytes())
def require(t):
    if not t:raise ValueError('inconsistent certificate')
def logarithm(x):
    y=(x-1)/(x+1)
    require(0<y<1)
    lower=sum(2*y**i/i for i in range(1,62,2))
    return lower,lower+2*y**63/(63*(1-y*y))
def enclose(rate,left):
    a,b=logarithm(1/rate);c,d=logarithm(Q(2))
    scale=10**15
    require(Q(left,scale)**2<8*a/d<8*b/c<Q(left+1,scale)**2)
    print(f'{rate} gives C in ({left//scale}.{left%scale:015d}, {(left+1)//scale}.{(left+1)%scale:015d})')
require(j['witness_sha256']==hashlib.sha256((root/(name+'.json')).read_bytes()).hexdigest()=='f45542856edb5b41a26c17e0a19561f960d56cfccbb5012b5dc31bd746afc105')
old=Q(j['benchmark']);new=Q(j['rate'])
require(old==Q(58051852769,10**11) and new==Q(580518528,10**9) and new-old==Q(31,10**11))
require(Q(j['aux'])-new==Q(82,10**12))
require(list(map(Q,j['conversion']))==[Q(n,10**15) for n in [2505331884733289,2505331884733290]])
enclose(old,2505331885963317)
enclose(new,2505331884733289)
require(new<Q(17,25) and 2*Q(17,25)**2<1)
print('PASS. The volume target exceeds both the new rate and the restricted upper rate.')
