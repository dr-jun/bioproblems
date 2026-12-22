# PMC7971879 · Eqs. (1)–(9), S1 Text Eqs. (7)–(12), Table S2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7971879/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

f,g,h,x,y,k,z=s.symbols('f g h x y k z',positive=True)
W=s.Matrix([[0,R(1,2),0],[1,0,1],[0,R(1,2),0]])
F=s.Matrix([f,g,h])
check('weighted senders',sum(W*F),sum(F))
check('middle cell', (W*F)[1],f+h)
check('edge imbalance', (W*s.ones(3,1))[1]-(W*s.ones(3,1))[0],R(3,2))
check('isolated sender omitted',sum(s.diag(W,0)*s.Matrix([f,g,h,x])),sum(F))
H=lambda X:X/(k+X)
check('reception contrast',H(y)-H(x),k*(y-x)/((k+y)*(k+x)))
check('gate off',H(0))
check('supplement T S2', (x**4/(k**4+x**4)).subs(x,k),R(1,2))
check('unequal exponents hypothetical only', (x**3/(k**4+x**3)).subs({x:2,k:2}),R(1,3))
check('signal inhibition', k/(k+z)-1,-H(z))

payload = dict(problem_id='multiscale-model-single-transcriptomic-nalpcbi1008571', tool='SymPy', verified=True,
               source_sha256='7b182e48f655c87027e40dbc2e82a14b4d761572e06b8b1cee6e151df962ec53', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
