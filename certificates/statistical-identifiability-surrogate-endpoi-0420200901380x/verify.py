import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

# Rows encode disjoint masses. Each tuple is (m,t,a,c,b), as in Lean.
def complete(a,b):
    m,t,c=6,3,2
    x=max(0,b+c-a)
    v=Matrix([x,c-x,b-x,a-b-c+x,t-b,m-a-t+b])
    assert min(v)>=0
    return v
A=Matrix.hstack(complete(3,1),complete(5,2))
B=A[:,::-1]
def measured(X):
    return (ones(1,6)*X,Matrix([[1,0,1,0,1,0]])*X, Matrix([[1,1,0,0,0,0]])*X, sum(X[:4,:]))
def risks(X):
    return [((X[2,j]+X[3,j])/sum(X[:4,j]),(X[0,j]+X[2,j])/sum(X[:4,j])) for j in range(2)]
check('same observed masses including closeout',measured(A)==measured(B))
check('no named joint risk fixed',all(x!=y for pair,other in zip(risks(A),risks(B)) for x,y in zip(pair,other)))
check('interior joint risks',risks(A)==[(S(1)/3,S(1)/3),(S(3)/5,S(2)/5)])
a,c=symbols('a c')
g=Matrix([1-c/a,1-(4-c)/(8-a)])
check('monotone no closeout joint dimension 2',g.jacobian([a,c]).det().subs({a:3,c:2})!=0)
check('marginal dimension 1',Matrix([1-c/6,1-(4-c)/6]).jacobian([a,c]).rank()==1)
check('closeout joint dimension 1',g.subs(c,2).jacobian([a]).rank()==1)
check('boundary extrema',all(min(b,a)-max(0,b-m+a)>=0 for m in range(1,13) for a in range(m+1) for b in range(m+1)))

result = dict(problem_id='statistical-identifiability-surrogate-endpoi-0420200901380x', tool="SymPy", source_sha256='471d9f43c75c7a73c84422f04b96b99a60cebf1c55e39d1036902088878ee0f7',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
