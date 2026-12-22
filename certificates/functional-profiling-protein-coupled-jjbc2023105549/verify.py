# PMC10796979 · Results Figs. 1–3, 5 and relative activity metric · https://pmc.ncbi.nlm.nih.gov/articles/PMC10796979/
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

g,b,G,B,x,y,z,w=s.symbols('g b G B x y z w',positive=True)
f=(g/x)/(b/y)/((G/z)/(B/w))
check('bias ratio',f,g*y*z*B/(x*b*G*w))
check('change pathway gain',((3*g/x)/(7*b/y))/((3*G/z)/(7*B/w)),f)
check('swap reference',1/f,x*b*G*w/(g*y*z*B))
for v,t in zip([1,2,4],[2,1,R(1,2)]):
    check('vary arrestin maximum '+str(v),f.subs({g:1,b:v,G:1,B:1,x:1,y:2,z:1,w:1}),t)
check('shared reference potency factors',s.diff(f,y),g*z*B/(x*b*G*w))

payload = dict(problem_id='functional-profiling-protein-coupled-jjbc2023105549', tool='SymPy', verified=True,
               source_sha256='2cd25ada1a559a19a256d36040d966a25b09d025f2f877e4475a884122df8cc5', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
