# PMC8217983 · Eqs. (1)–(12), (20)–(23), Table 1, Constraints in drug administration · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217983/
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

v,w,z,p,c,q,l=s.symbols('V W Z D C Q L',positive=True)
A=s.Matrix([[-(p+c)/v,p/w,0],[p/v,-p/w,0],[q/v,0,-l/z]])
B=s.Matrix([1,0,0]); C=s.Matrix([[0,0,1/z]])
wrong=A.copy();wrong[0,0]=-(p-c)/v
check("Eq 7 signed excess",wrong[0,0]-A[0,0],2*c/v)
check("correct central plus peripheral loss",A[0,0]+A[1,0],-c/v)
check("printed 2 by 2 determinant",wrong[:2,:2].det(),-c*p/(v*w))
check("physical 2 by 2 determinant",A[:2,:2].det(),c*p/(v*w))
check("initial kernel",(C*B)[0])
check("first derivative",(C*A*B)[0],q/(v*z))
check("zero frequency",(-C*A.inv()*B)[0],q/(c*l))
x=s.Matrix(s.symbols('x:3')); adj=s.Matrix(s.symbols('w:3'))
err,u=s.symbols('e u')
check("adjoint boundary integrand",((-A.T*adj+C.T*err).dot(x)+adj.dot(A*x+B*u)),err*(C*x)[0]+adj[0]*u)
for cr in [0,80]:
    sub={v:R('11.9'),w:R('18.7'),z:R('45.1'),p:R('7.98'),c:R('.0613')*cr+R('1.9'),q:R('1.9'),l:R('.0147')*cr+R('2.19')}
    check('steady state residual '+str(cr),(-C*A.inv()*B)[0].subs(sub)*(2*c*l/q).subs(sub),2)
g,h,i,r,t=s.symbols('g h i r t')
G=s.Matrix([[g,h],[h,i]]); rhs=s.Matrix([r,t]); sol=G.inv()*rhs
du=s.Matrix(s.symbols('a:2'))
J=lambda x:x.dot(G*x)/2-rhs.dot(x)
check('two-window cost gap',J(sol+du)-J(sol),du.dot(G*du)/2)

payload = dict(problem_id='optimal-control-colistin-dosage-selection-10928021097696', tool='SymPy', verified=True,
               source_sha256='b819732eece8929b1689502c0e2eaa789bdcfa0aca02926c8994ebed4bf9b591', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
