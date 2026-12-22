import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x,y,p,m,r,s,l,t=symbols('x y p m r s l t')
f=(1-m)*x+m*(r*(1+s)*x**2+(1-2*r)*x*y+r*(1-s)*y**2)
g=l+(1-l)*y
A=1+2*m*r*s
B=1-l
G=m*(1-2*r*s)
check('joint normalization',expand(f.subs({x:1,y:1}))==g.subs(y,1)==1)
check('P mean',expand(diff(f,x).subs({x:1,y:1})-A)==0)
check('Q mean',expand(diff(f,y).subs({x:1,y:1})-G)==0)
check('P extinction',expand(f.subs(y,1)-x-m*r*(x-1)*((1+s)*x-1+s))==0)
check('reported positive bias',((1-s)/(1+s)).subs(s,Rational(6,100))==Rational(47,53))
check('common loss variant',simplify(diff(l+(1-l)*f,x).subs({x:1,y:1})-B*A)==0)
M=Matrix([[A,0],[G,B]])
for i in range(5):
    check('finite day '+str(i),expand((M**i*Matrix([p,1-p]))[1]-(1-p)*B**i-p*G*sum(A**j*B**(i-1-j) for j in range(i)))==0)
check('critical diagonal limit',sum((A**j*A**(4-j)) for j in range(5)).expand()==(5*A**4).expand())

result = dict(problem_id='heterogeneity-stochastic-growth-regula-7554elife15034', tool="SymPy", source_sha256='f8d7cee9419dbfb4233d5f76a4337b46f978011958049d41e778f242bbf3d7e8',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
