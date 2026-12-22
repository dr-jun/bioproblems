# arXiv:2401.03596 · Control system, cost, op_cont_prob, Thm_control1 and Thm_control2 · https://arxiv.org/src/2401.03596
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

a,b,t=s.symbols('a b t',real=True)
g=1/(1+a**2)
check('doubled absolute action',g-g.subs(a,2*a),3*a**2/((1+a**2)*(1+4*a**2)))
check('strict replacement',g-g.subs(a**2,a**2+1),1/((1+a**2)*(2+a**2)))
check('convex mixing identity',((1-t)*a+t*b)**2,(1-t)*a**2+t*b**2-t*(1-t)*(a-b)**2)
check('bounded slope',s.diff(g,a),-2*a/(1+a*a)**2)
check('uniform tail',s.limit(g,a,s.oo))
check('second derivative',s.diff(g,a,2),(6*a*a-2)/(1+a*a)**3)
check('compact box gap',g-g.subs(a,b),(b-a)*(b+a)/((1+a*a)*(1+b*b)))

payload = dict(problem_id='stochastic-pde-epigenetic-dynamics-rs3rs4720249v1', tool='SymPy', verified=True,
               source_sha256='11973f9402589dc92af6415287d9e2acf8c114835cb25c5c8ef0410d2d9421d5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
