import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

# Tables 4–6. Row per observed design/treatment mean. Column space is additive.
designs=['acar plac','acar SUal','benf plac','metf plac','acar metf plac','metf SUal','migl plac','piog plac','metf piog','piog rosi','plac rosi','metf rosi','rosi SUal','plac sita','plac vild']
edges=[(k,j) for k,s in enumerate(designs,1) for j in s.split()]
t=sorted({j for k,j in edges})
X=Matrix([[int(i==k) for i in range(1,16)]+[int(l==j) for l in t] for k,j in edges])
check('published incidence',(len(t),X.rows,X.cols,X.rank())==(10,31,25,24))
C=Matrix.hstack(*X.T.nullspace())
check('cycle dimension',C.cols==7 and C.T*X==zeros(7,25))
ranks=[C.extract([i for i,(d,_) in enumerate(edges) if d==k],range(7)).rank() for k in range(1,16)]
check('detachment ranks',ranks==[1,1,0,1,2,1,0,1,1,1,1,1,1,0,0])
check('4 uninvolved designs',[i+1 for i,r in enumerate(ranks) if r==0]==[3,7,14,15])
P=C*(C.T*C).inv()*C.T
check('residual projection',P*P==P and P*X==zeros(31,25))
check('no unique attribution for paired shifts',P[:,0]==-P[:,1] and P[:,0]!=zeros(31,1))

result = dict(problem_id='network-meta-made-easy-86147122881461', tool="SymPy", source_sha256='ec69ac1db883d63d5aaedd14400ab4e3b0550256b9803be0569193a4d36bfd75',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
