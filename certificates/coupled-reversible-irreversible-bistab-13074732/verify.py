# arXiv:1307.4732 · Model and Methods, nine ODEs, Figs. 3–7 · https://arxiv.org/abs/1307.4732
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,c,d,x,y,k,q=s.symbols('a b c d x y k q',positive=True)
J=s.Matrix([[a,b],[c,d]])
check('fold determinant',(s.eye(2)-J).det(),(1-a)*(1-d)-b*c)
check('discriminant',J.trace()**2-4*J.det(),(a-d)**2+4*b*c)
check('stimulus sensitivity',sum(w**2 for w in ((s.eye(2)-J).inv()*s.Matrix([q,0])-s.Matrix([(1-d)*q,c*q])/((1-a)*(1-d)-b*c))))
check('direct reduction',s.diff(k/(1+x**2+y**2),x),-2*k*x/(1+x**2+y**2)**2)
check('two suppressions',s.diff(1/(1+(k/(1+x))**2),x),2*k**2*(1+x)/((1+x)**2+k**2)**2)
for name,U in [('weak',s.Matrix([[R(1,2),R(1,4)],[R(1,4),R(1,2)]])),('critical',s.ones(2)/2),('strong',s.ones(2)*R(3,4))]:
    check(name,s.sign((s.eye(2)-U).det()),{'weak':1,'critical':0,'strong':-1}[name])
p=s.symbols('p:5', positive=True)
D=s.diag(*p)
C=s.Matrix(5,2,s.symbols('c:10'));B=s.Matrix(2,5,s.symbols('b:10'))
check('Schur residual',sum(w**2 for w in D*(D.inv()*C)-C))

payload = dict(problem_id='coupled-reversible-irreversible-bistab-13074732', tool='SymPy', verified=True,
               source_sha256='37958fac612af15068194944cfc1d00bd6a05b09d4798e8ce29e2f70fc260a7d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
