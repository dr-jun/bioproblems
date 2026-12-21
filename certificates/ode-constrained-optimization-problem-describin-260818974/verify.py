# arXiv:2608.18974 · Problem (P), SistemaControlado, funcionalObjetivo, adjoint_system_ode, VI_PMP_expanded and projection proposition · https://arxiv.org/abs/2608.18974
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

u,o,c,z,p,q,k,l,r,t,b,A,d,m,w,j,G,H=s.symbols('u o c z p q k l r t b A d m w j G H')
rho=s.Function('rho')(o)
F=rho*u*(t-u)-k*c*u*o
B=b*(d-o)-A*u*o/(m+o)+(1-z)*w*u
Y=p*F+q*B+G*c+H*z
check('cytotoxic gradient',s.diff(Y,c),G-p*k*u*o)
check('vascular gradient',s.diff(Y,z),H-q*w*u)
check('adjoint tumor',s.diff(Y,u),p*(rho*(t-2*u)-k*c*o)+q*(-A*o/(m+o)+(1-z)*w))
check('adjoint oxygen',s.diff(Y,o),p*(s.diff(rho,o)*u*(t-u)-k*c*u)+q*(-b-A*u*m/(m+o)**2))
check('budget decomposition',(c-u)**2-(z-u)**2,(c-z)**2+2*(z-u+j)*(c-z)-2*j*(c-z))
check('oxygen upper face',B.subs({o:d+w*t/b,u:t}),-z*w*t-A*t*(d+w*t/b)/(m+d+w*t/b))

payload = dict(problem_id='ode-constrained-optimization-problem-describin-260818974', tool='SymPy', verified=True,
               source_sha256='fb751924985bafdbecb6fa656b18296baae66bf15d94bb7d9e787494630ed82d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
