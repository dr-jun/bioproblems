"""Independent mathematical checks. 2108.10000, Results, Analytical framework to Well-mixed population growth, Summary of theoretical predictions."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

from math import comb
n, l, d, a, D, lam, delta, u, x, z, w = s.symbols('n l d a D lam delta u x z w', positive=True)
growth = lambda y, q: lam*y*(1-q) - delta*y
same('vacancy and full-lattice switch', growth(n,0)-growth(n,1),lam*n)
same('fractal surface correction', growth(n,1-a*n**(D/d-1)),lam*a*n**(D/d)-delta*n)
same('density normalization', growth(n,1-a*n**(D/d-1)).subs(n,l*u)/l,lam*a*l**(D/d-1)*u**(D/d)-delta*u)
same('shell first derivative at zero thickness',s.diff(1-(1-x)**d,x).subs(x,0),d)
same('shell quadratic remainder coefficient',s.diff(1-(1-x)**d,x,2).subs(x,0),d*(1-d))
check('d=2 D=3/2 a=1 n=256 gives 64 surface cells, printed 32',256**Q(3,4)==64 and 2*s.sqrt(256)==32)
check('radial table n=256 gives one instead of 31',256*(1-(1-Q(1,16))**2)==31)
for L in range(1,19):
    for N in range(1,L+1):
        for W in range(L):
            exact=Q(comb(L-1-W,N-1-W) if N>W else 0,comb(L-1,N-1))
            check_at=Q(comb(N-1,W),comb(L-1,W))
            if not (exact==check_at and 0<=exact<=(Q(N,L))**W and (W!=L-1 or exact==int(N==L))):
                raise ArithmeticError((L,N,W))
check('hypergeometric, dominance and global switch for all sizes through 18',True)
same('fixed degree generalized logistic',growth(u,u**w),lam*u*(1-s.exp(w*s.log(u)))-delta*u)
same('Gompertz first derivative at full occupancy',s.diff(1-s.exp(-w*z),z).subs(z,0),w)
same('quadratic coefficient',s.diff(1-s.exp(-w*z),z,2).subs(z,0),-w**2)
same('drift at saturation',growth(1,s.S.One),-delta)

report = dict(problem_id="universal-principles-cell-population-growth-210810000", tool="sympy-"+s.__version__, verified=True,
              source_sha256="67c5c2ffceb7e175ec44445c87e3adcb3edbc9bcd8f0d28504371fb1cdfea627", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
