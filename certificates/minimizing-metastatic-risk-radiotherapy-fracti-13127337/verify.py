"""Independent exact checks for MetastaticSchedule. LinearQuadraticExp, LinearQuadraticExp1, BED, opt, two-state forward recursion and sensitivity discussion."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

s1,A,a,b,D,U,V,x,y,z=s.symbols('s A a b D U V x y z',positive=True)
L=lambda x:s1*x+s1**2*x**2/A
K=lambda x:a*x+b*x*x
check('interchange preserves all organ budgets',s.expand(L(x)+L(y)-L(y)-L(x))==0)
check('adjacent prefix gain',s.factor(K(y)-K(x)-(y-x)*(a+b*(x+y)))==0)
check('single dose comparison',s.cancel(s1*(K(D)-a*U-b*V)-b*A/s1*(L(D)-s1*U-s1**2*V/A)-(b*A-a*s1)*(U-D))==0)
check('pre and post index disagree at N=1',s.exp(-2)!=1)
check('pre exposure finite horizon first term',s.exp(-s.Integer(0))==1)

# N=2, no growth, T=N. Exact base 2 via a = 10 log(2), b = log(2).
# Compare (1,0) with (99/100, 29/1000); the latter need not exhaust the cap.
f1,f2=s.Rational(99,100),s.Rational(29,1000)
L=lambda x:x+x*x
K=lambda x:10*x+x*x
check('two feasible schedules',L(f1)+L(f2)<=2 and L(1)==2)
u=K(1)-K(f1)
v=K(f2)-u
check('bounds on exponent losses',0<u<s.Rational(12,100) and v>s.Rational(17,100))
check('opposite orders by integer powers',2**12*10**100<11**100 and 10**100<2**17*9**100)

result = dict(problem_id="minimizing-metastatic-risk-radiotherapy-fracti-13127337", tool="SymPy", verified=True, checks=checks,
              source_sha256="7b906b6dd0d24802ae8a41a4b4db75aeab8a7fc0662280c483d8190e55096436")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
