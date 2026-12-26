"""Countercheck of two tempting shortcuts. Exact integer inequalities."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
if not __debug__:raise RuntimeError("assertions disabled")
def trig(t):
    return F(10**8-t*t,10**8+t*t),F(20000*t,10**8+t*t)
def gap():
    # A=4769.9, D=9000 lie in neither the exact rectangular tables nor the original
    # high-d proof. This is a parameter witness, not a counterexample to the theorem.
    x=F(31415927,10**7)*F(51,360)
    hi=sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(7))
    lo=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(8))
    assert 0<hi/lo<F(47699,100000)<F(4770,10000)
    assert trig(9000)[0]**2<F(1,3)
    table=Path(__file__).resolve().parent/'direct.txt'
    for line in table.read_text(encoding='ascii').splitlines():
        a,b,c,d=map(int,line.split()[:4])
        assert not (a*10<=47699<=b*10 and c<=9000<=d)
    print("old parameter gap detected: A=4769.9, D=9000")
def no_third():
    head=(Path(__file__).resolve().parent/'faces.txt').read_text(encoding='ascii').splitlines()[0].split()
    assert head[0]=='0a4460460'
    V=list(map(int,head[1:]))
    a,b=trig(4800)
    c,s=trig(5300)
    # U=(c,0,+-s) both meet target with n=(1,-1,-1)/sqrt(3), same radius a_angle.
    k=a*a-b*b
    assert k<0 and c<s and (c-s)**2<3*k*k
    # misses the four normalized rays
    for j in range(0,12,3):
        x,y,z=V[j:j+3]
        assert max(0,x-y-z)**2<3*a*a*(x*x+y*y+z*z)
    # m=(-1,0,0), equal radius, misses the four first-color trial sites
    # and its enlargement to cos(radius)=3/5 is still disjoint from the target.
    assert a>F(3,5)
    k2=F(3,5)*a-F(4,5)*b
    assert k2<0 and 3*k2*k2<1
    print("first leaf without extra intersection: true missed target found")
if __name__=='__main__':
    gap()
    no_third()
