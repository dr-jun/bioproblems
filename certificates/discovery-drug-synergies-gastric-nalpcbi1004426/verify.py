"""Exact checks. PMC4567168, Figs. 3–4, S3 Dataset pcbi.1004426.s004.zginml, logical model simulation and growth definition. https://pmc.ncbi.nlm.nih.gov/articles/PMC4567168/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

from itertools import combinations, product
# S3 Dataset, AGS_ReducedModel_12May2015. Inputs GSK3=0 and beta=1 before clamping.
targets=(0,2,3,4,5,6,7)
def rules(x):
    m,e,t,p,a,i,g,b,u,v=x
    neg3=not e and not t and not a and p and i
    neg2=(not a and not e and t and p and i and (g or b)) or (not a and not t and not (p and i and not e))
    neg1=(e and t and not a) or (not e and a and not p) or (not e and t and not a and not (p and i and (g or b)))
    pos3=e and i and (not t or b)
    pos2=((t and b) or not t) and not (e and i)
    pos1=e and i and g and t and not b
    assert sum(map(int,(neg1,neg2,neg3)))<=1 and sum(map(int,(pos1,pos2,pos3)))<=1
    return tuple(map(int,(not (e and t and p and a and not g and not b),
        m or (not e and not a), not p, not e and not p,
        (i and (b or g or not t)) or (not e and not t and not a and g),
        not (t and e) or b or g,g,b,neg1+2*neg2+3*neg3,pos1+2*pos2+3*pos3)))
def classify(block):
    fixed={6:0,7:1}
    fixed.update({i:0 for i in block})
    states=list(product(*[([fixed[i]] if i in fixed else range(2 if i<8 else 4)) for i in range(10)]))
    adj={x:[] for x in states}
    rev={x:[] for x in states}
    for x in states:
        for j,y in enumerate(rules(x)):
            if j not in fixed and x[j]!=y:
                z=x[:j]+(x[j]+(1 if x[j]<y else -1),)+x[j+1:]
                adj[x].append(z)
                rev[z].append(x)
    def closure(root,edges):
        seen={root}
        queue=[root]
        for x in queue:
            for y in edges[x]:
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return seen
    # Follow components until no proper descendant remains. Reverse coverage
    # certifies uniqueness from every possible initial state, including cycles.
    root=states[0]
    while True:
        C=closure(root,adj)
        R=closure(root,rev)
        if not C-R: break
        root=min(C-R)
    assert R==set(states) and all(set(adj[x])<=C for x in C)
    return len(C),s.Rational(sum(x[9]-x[8] for x in C),len(C))
res={p:classify(p) for n in range(3) for p in combinations(targets,n)}
pairs=[(i,j) for i,j in combinations(targets,2) if res[i,j][1]<min(res[i,][1],res[j,][1])]
expect=[(1,3),(8,s.Rational(3,2)),(1,3),(1,3),(1,2),(1,1),(1,3),(1,-1),
(4,s.Rational(3,2)),(1,1),(48,s.Rational(1,2)),(16,s.Rational(1,2)),(8,s.Rational(3,2)),(448,0),
(1,3),(1,1),(1,0),(1,3),(1,3),(1,2),(1,1),(1,3),(1,-1),(1,1),(1,2),(1,-1),(1,1),(1,-1),(1,-1)]
assert len(res)==len(expect)==29
for (idx,e),(n,a) in zip(res.items(),expect):
    check("terminal component and growth "+str((idx,n,a)),(e[0]-n)**2+(e[1]-a)**2)
check("strict paired effects",int(pairs!=[(0,3),(0,4),(0,5),(2,4),(2,5)]))

payload = dict(problem_id="discovery-drug-synergies-gastric-nalpcbi1004426", tool="SymPy", checks=checks,
               source_sha256="0e77beb19a26c761ab263435fa1c2aae78e3835a50974e185f00926da79feeca", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
