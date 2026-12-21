# PMC2580821 · Materials and Methods Eq. 1 (e002), Figs. 1–2 and S1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2580821/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,y,n=s.symbols('x y n')
h=R(139,9)
f=R(9,70)*(1+h*x*x+n*y*y+h*n*x*x*y*y)/(1+x*x+y*y+x*x*y*y)-x
check('interaction',s.diff(f,y),R(9,35)*y*(n-1)*(1+h*x*x)/((1+x*x)*(1+y*y)**2))
g=f.subs(n,1)
check('cubic',g*(1+x*x),-(x-R(1,5))*(x-R(1,2))*(x-R(9,7)))
for a in [R(1,5),R(1,2),R(9,7)]:
 check('root '+str(a),g.subs(x,a))
 check('linear sign '+str(a),s.sign(s.cancel(s.diff(g,x)).subs(x,a)),1 if a==R(1,2) else -1)

payload = dict(problem_id='multistable-decision-switches-flexible-nalpcbi1000235', tool='SymPy', verified=True,
               source_sha256='5055ecdfc213f954359c0ab225a1766751de69487484798c106acca837f0eb97', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
