"""Rational certificate for hybrid-proof.md. Python standard library only."""
from fractions import Fraction as F
from math import isqrt

S = 10**12
PI = F(3141592653589, S)
PU = PI + F(1,S)
H, T, K, P = 21, 62, 7, 448
TARGET = F(5290808,10000)
RADII = range(34,101)

def check(test, name):
    if not test:
        raise ArithmeticError(name)

def atan(q,n):
    return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))

def floor_root(x):
    return isqrt(x.numerator*S*S//x.denominator)

def up(x):
    return F(-(-x.numerator*S//x.denominator),S)

def down(x):
    return F(x.numerator*S//x.denominator,S)

def cap_angle(c,x):
    # v <= c/sqrt(1-x^2). Use 2 atan(sqrt((1-v)/(1+v))) as an upper bound.
    v = down(c*S/(1+floor_root(1-x*x)))
    y = 1+floor_root((1-v)/(1+v))
    check(0 <= y <= S,'angle')
    # Alternating arctangent through degree 41, upper rounding in Horner form.
    val = 0
    for j in range(20,-1,-1):
        val = -(-((-1)**j*S)//(2*j+1)) - (-val*y*y//(S*S))
    return F(2*y*val,S*S)

def lens_fee(c,n=64):
    # Returns pi times the fraction of the unit sphere in a pair of caps.
    if 2*c*c >= 1:
        return F(0)
    w = F(floor_root(1-c*c),S)-c
    return up((w+F(1,S))*sum(cap_angle(c,c+w*F(2*i+1,2*n)) for i in range(n))/(2*n))

def tangent(n):
    x = PI/n
    sn = x-x**3/6+x**5/120-x**7/5040
    cs = 1-x*x/2+x**4/24-x**6/720+x**8/40320
    return down(n*sn/cs)

COEFF = [(n,tangent(n)) for n in range(3,12)] + [(12,PI)]
def area(q):
    return min(c*q+P*(n-6) for n,c in COEFF)

def delta(r):
    x=F(r-70,30)
    return F(112,10)+F(43,10)*x-F(91,100)*x*x

def diagonal(r):
    u=delta(r)
    return 2*u*u*r*(r+2*u/3)

def product(r,s):
    a,b = delta(r), delta(s)
    return (a+b)**2*(r*s+(r+s)*(a+b)/6-(r-s)*(a-b)/2-(a-b)**2/4)

def coefficients():
    a={34: 2*delta(34)**2*(34+311+2*delta(34)/3)}
    for r in range(35,101):
        a[r]=a[r-1]+diagonal(r)+diagonal(r-1)-product(r,r-1)
    loss=max(((a[r]-a[s])*(r-s)+product(r,s)-diagonal(r)-diagonal(s))/(r-s)**2
             for r in RADII for s in range(34,r))
    return {r:a[r]-loss*(r-34) for r in RADII}

A=coefficients()
def shell(r):
    b=A[r]*r-diagonal(r)
    check(A[r]>0 and b>0,'positive shell')
    t = r+2*b/A[r]
    C = A[r]**2/(4*b)
    return t,C,4*t*C

def raw(r,s,g):
    t,c,_ = shell(r)
    return c*(s*s-(r+s+g-t)**2)

def row(r):
    t,_,w = shell(r)
    D = delta(r)
    R = r+D
    check(t >= R+H,'wall credit domain')
    def residual(g):
        u = D+H-g
        return PU*u*u*(R-u/3)-K*area((T-g)*(2*r-T+g))
    def net(g):
        return residual(g)-PI*w*(t-r-g)/(2*t)
    cutoff = 20 if r < 80 else 15
    check(residual(cutoff)<=0 and residual(D+H)<=0,('cutoff',r))
    e = max(net(0),net(cutoff))
    z = w*lens_fee(r/t)
    short = min(F(cutoff),34+F(23,40)*(r+34)-r)
    if short < cutoff:
        check(max(net(short),net(cutoff))+2*z<=0,('corner',r))
    f2 = max(0,e,2*e+z)
    f3 = max(f2,3*e+3*z)
    f4 = max(f3,4*e+5*z) if r>=85 else f3
    f6 = max(f4,5*e+8*z,6*e+12*z) if r>=85 else f3
    base = PI*(F(4,3)*R**3-w)
    check(base>0,'positive mass')
    return base-f2,f3-f2,base-f4,base-f6

def verify():
    check(PI < 16*atan(5,12)-4*atan(239,5),'pi lower')
    check(PU > 16*atan(5,13)-4*atan(239,6),'pi upper')
    for r in RADII:
        for s in range(r,101):
            a,b = delta(r), delta(s)
            u = a+b
            check(0<a<16 and 0<b<16,"radii")
            L = 12*r*s+2*(r+s)*u-6*(r-s)*(a-b)-3*(a-b)**2
            check(L >= u*(4*(r+s)+2*u),'chord')
            check(raw(r,s,0)+raw(s,r,0)>=u*u*L/12,'tangent')
            check(raw(r,s,u)+raw(s,r,u)>=0,('endpoint',r,s))
    values = [row(r) for r in RADII]
    masses,extras,m4,m6 = zip(*values)
    from pathlib import Path
    from math import floor, ceil
    import re
    text = Path(__file__).with_name("Hybrid.lean").read_text(encoding="utf8")
    table = text.split("def rows :",1)[1].split("def item",1)[0]
    given = [tuple(map(int,t)) for t in re.findall(r'\((-?\d+), (\d+), (-?\d+)\)',table)]
    check(given==[(floor(a),ceil(b),floor(d)) for a,b,_,d in values], "Lean table")
    bound = sum(masses)-sum(sorted(extras)[-8:])+12*K*P
    thin = sum(m4)+12*K*P
    thin2 = sum(m6)+12*K*P
    s = TARGET
    volume = s**3
    full = (s-42)**3+42*s*s
    a = 230
    short = (1-F(28,a))*volume + (1764-28*a)*2*F(floor_root(volume/a),S)+1764*a-42**3
    narrow = ((1-F(42,a))**2+F(28,a))*volume
    for name,lhs,rhs in [('standard',bound,full),('one short',thin,short),('two short',thin2,narrow)]:
        print(name,down(lhs),float(lhs-rhs))
        check(lhs>rhs,name)
    print('V >',s,'cubed =',volume)

if __name__=='__main__':
    verify()
