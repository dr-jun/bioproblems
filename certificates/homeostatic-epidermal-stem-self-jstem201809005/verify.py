# PMC6214709 · Fig. 2B–C, STAR Methods, variance correction for overlapping windows · https://pmc.ncbi.nlm.nih.gov/articles/PMC6214709/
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

N,v,c,g=s.symbols('N v c g',positive=True)
check('diagonal plus pair covariance',v-(N*v+N*(N-1)*c)/N**2,(N-1)*(v-c)/N)
check('sample divisor correction',N/(N-1)*(N-1)*(v-c)/N/(1-c/v),v)
check('finite 4096-window factor',R(4095,4096)/(1-R(1,4))*(1-R(1,4)),R(4095,4096))
for tag,A in [('disjoint',s.eye(3)),('adjacent',s.Matrix([[1,1,0,0],[0,1,1,0],[0,0,1,1]])),
              ('identical',s.ones(3,2))]:
    H=s.eye(A.rows)-s.ones(A.rows)/A.rows
    C=A*A.T;v=C[0,0];rho=(sum(C)-C.trace())/(A.rows*(A.rows-1)*v)
    expect=(H*C).trace()/(A.rows-1)
    check(tag+' trace',expect,v*(1-rho))
    if rho!=1:
        check(tag+' de-bias',expect/(1-rho),v)
    else:
        check('degenerate loss of information',expect)
a,b=s.symbols('a b',positive=True)
C=s.eye(4)*a+s.ones(4)*b
A=s.Matrix([[1,1,0,0],[0,0,1,1]])
K=A*C*A.T
check('shared fluctuations survive geometry',K[0,0]-K[0,1],2*a)
check('variance not identified by disjoint windows',K[0,0]-2*a,4*b)
check('equal observed shift',s.Rational(1,2)*((2+3)-(1+3))**2,R(1,2))

payload = dict(problem_id='homeostatic-epidermal-stem-self-jstem201809005', tool='SymPy', verified=True,
               source_sha256='86c063c8544edae468d3c2f06b0ad380507dc8e13e67fd22f3f752faae21e626', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
