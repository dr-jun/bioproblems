# PMC8450605 · Eqs. (1)–(2), Table 1, Figs. 1–4 and Methods on resumption · https://pmc.ncbi.nlm.nih.gov/articles/PMC8450605/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,d,t,x,u,v,h=s.symbols('a b d t x u v h',positive=True)
F=lambda z:a+(z-a)*u
G=lambda z:v*z
check('rise derivative',s.diff(a*(1-s.exp(-b*t)),t),a*b*s.exp(-b*t))
check('resumption',a*(1-(1-x/a)*u),F(x))
check('two changes',F(G(x))-G(F(x)),a*(1-v)*(1-u))
check('gap under rise',F(x+h)-F(x),h*u)
check('gap under decay',G(x+h)-G(x),h*v)
check('steady level',a*(1-s.exp(-b*s.log(10)/b)),9*a/10)
for i,(A,B,D) in enumerate([(163,'6.5','3.1'),('90.9','18.8','.94'),('351.5',2,'4.1')]):
    for j,(f,L,m) in enumerate([(R(A)/(R(A)-74),R(B),[5674,45632,682][i]),(R(10),R(B),[21592,62452,6643][i]),(R('0.9')*R(A)/74,R(D),[3060,136,8593][i])]):
        # compare m/1000 <= L log2(f) < (m+1)/1000 by rational powers
        U,V=s.fraction(L)
        check(f'crossing {i} {j} lower {m}',int(bool(2**(m*int(V))<=f**(1000*int(U))<2**((m+1)*int(V)))),1)

payload = dict(problem_id='missed-doses-therapeutic-methotrexate-47oarrrs329178', tool='SymPy', verified=True,
               source_sha256='b6d9ddc1b4e3771cde44a2010d4fdd741d08cbb1e9e09eb10f8122a649eccd95', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
