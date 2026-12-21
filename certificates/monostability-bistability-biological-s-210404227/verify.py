# arXiv:2104.04227v1, Intro main theorem, Preliminary results system, At_most_bistability.tex theorem and curvature criterion
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

x=sy.symbols('x',positive=True)
f=sy.Function('f')(x)
for sign in (1,-1):
    p=sign*f.diff(x)
    factor=(p**(-R(1,2))).diff(x,2)*4*p**R(5,2)
    expected=3*f.diff(x,2)**2-2*f.diff(x)*f.diff(x,3)
    verify('curvature sign '+str(sign),sy.simplify(factor-expected)==0,expected)
g=1+1/(1+x)
verify('affine reciprocal root',sy.simplify(1/sy.sqrt(-g.diff(x))-(1+x))==0,g)
verify('summary coefficient fails',sy.simplify(g.diff(x)*g.diff(x,3)-g.diff(x,2)**2)==2/(x+1)**6,2/(x+1)**6)
# admissible decreasing pair, both strictly convex after transform
h=1/(1+x)**2
F=4*h.subs(x,4*h)
verify('witness transform',(1/sy.sqrt(-h.diff(x))).diff(x,2).is_positive,1/sy.sqrt(-h.diff(x)))
verify('critical equality',F.subs(x,1)==1 and F.diff(x).subs(x,1)==1,sy.factor(F-x))

payload = dict(problem_id='monostability-bistability-biological-s-210404227', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "dbe189ca6c63374b17702a668b3d544a7be5e6c9ee153f1bf26687cb965265a7"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
