import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

u,v,f,g,l,r,a,b,z=symbols('u v f g l r a b z',positive=True)
P=(l*(u-a)**2+r*(u-b)**2)/2-f*u
q=(l*a+r*b+f)/(l+r)
check('stationarity',simplify(diff(P,u).subs(u,q))==0)
check('strict minimum',simplify(P-P.subs(u,q)-(l+r)*(u-q)**2/2)==0)
check('load sign',simplify(diff(P+2*f*u,u).subs(u,q)-2*f)==0)
check('no load invariance',simplify(q.subs({l:z*l,r:z*r,f:0},simultaneous=True)-q.subs(f,0))==0)
check('contrast sensitivity',simplify(diff(q.subs(f,0),l)-r*(a-b)/(l+r)**2)==0)
check('left dominance',q.subs({a:0,b:1,l:9,r:1,f:0})==S(1)/10)
check('right dominance',q.subs({a:0,b:1,l:1,r:9,f:0})==S(9)/10)
check('constant translation',simplify(q.subs({a:a+v,b:b+v},simultaneous=True)-q-v)==0)
check('load correction',simplify(q.subs({l:z*l,r:z*r},simultaneous=True)-q-f*(1/z-1)/(l+r))==0)
K=Matrix([[l,-l,0],[-l,l+r,-r],[0,-r,r]])
check('rigid kernel',K*ones(3,1)==zeros(3,1))
check('rigid clamp',K[1:,1:].det().expand()==l*r)
from itertools import product
x,y,q,mu,L,s=symbols('x y q mu L s')
U=Matrix([x,y,q])
force=zeros(3,1)
for i,j,k in product((-1,1),repeat=3):
    gradient=Matrix.hstack(i*(Matrix([s,0,0])-U),-j*U,-k*U)
    stress=mu*(gradient+gradient.T)+L*gradient.trace()*Matrix.eye(3)
    force+=stress*Matrix([i,j,k])/8
check('octahedral nodal equilibrium', (force+(L+4*mu)*U-Matrix([(L+2*mu)*s,0,0])).applyfunc(expand)==zeros(3,1))
check('fixed contrast',simplify(((L+2*mu)/(L+4*mu)).subs({L:2*z,mu:z})-S(2)/3)==0)
check('first material',simplify(((L+2*mu)/(L+4*mu)).subs({L:0,mu:1}))==S(1)/2)
check('second material',simplify(((L+2*mu)/(L+4*mu)).subs({L:16,mu:1}))==S(9)/10)


result = dict(problem_id='deformable-model-tracking-tumors-s115480090298x', tool="SymPy", source_sha256='9cb46202d0fc25851fca5b47b47b1bc920d0619f5d51b0f9ed3a78586ff0312d',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
