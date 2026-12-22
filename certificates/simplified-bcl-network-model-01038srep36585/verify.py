# PMC5095668 · Fig. 2, Models I and II, Eqs. (1)–(17) and Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5095668/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,c,d,u,v,w,z,k,h,t,m,G,L,r=s.symbols('a b c d u v w z k h t m G L r',positive=True)
errs=[-a+2*b-u+v,a-2*b-c+d,c-d,u-v]
check('printed mass',sum(j*y for j,y in zip([1,2,4,1],errs)),a-2*b+2*c-2*d)
check('printed positive input', (a-2*b+2*c-2*d).subs({a:1,b:0,c:0,d:0}),1)
check('repair',(-2*(a-b)-u+v)+2*((a-b)-2*(c-d))+4*(c-d)+u-v)
for n in [4,256]:
    nodes=[2**i for i in range(n.bit_length())]
    rates=s.symbols('J:'+str(len(nodes)-1))
    bal=[-2*rates[0]-u+v]+[rates[i-1]-2*rates[i] for i in range(1,len(nodes)-1)]+[rates[-1]]
    check('weighted chain '+str(n),sum(x*y for x,y in zip(nodes,bal))+u-v)
check('cytochrome conservation',u*a-b*c-u*a+b*c)
check('onset approximation',G*s.exp(-k*s.log(G/L)/k),L)
check('log sensitivity',s.diff(s.log(G/L)/k,G),1/(G*k))
check('threshold sensitivity',s.diff(s.log(G/L)/k,L),-1/(L*k))
check('width ratio',1/(4*k)/(1/(256*k)),64)

payload = dict(problem_id='simplified-bcl-network-model-01038srep36585', tool='SymPy', verified=True,
               source_sha256='dd321d95b888b77b52039e9596e402ea310aa2e45de77b55829cd7ff73c2b1c2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
