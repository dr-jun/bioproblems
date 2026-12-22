# PMC13627076 · Methods, generalized vascular, captured, interstitial and immune equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13627076/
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

I,O,A,D,X,L,F=s.symbols('I O A D X L F')
blood=I-O-A+D
wall=A+D-X
tissue=X-L+F
check('printed surplus',blood+wall+tissue-(I-O-L+F),2*D)
check('corrected balance',blood+(A-D-X)+tissue,I-O-L+F)
check('detachment only',(blood+wall+tissue).subs({I:0,O:0,A:0,D:1,X:0,L:0,F:0}),2)
check('molecular route',I-O-X+tissue,I-O-L+F)
a,d,x,l=s.symbols('a d x l',positive=True)
M=s.Matrix([[-a,d,0],[a,-d-x,0],[0,x,-l]])
check('drainage determinant',M.det(),-a*x*l)
check('capture trace',M[:2,:2].trace(),-a-d-x)
check('capture determinant',M[:2,:2].det(),a*x)
check('input to drainage gain',-l*M.inv()[2,0],1)
t=s.symbols('t')
check('steady tissue',(-M.inv()*s.Matrix([t,0,0]))[2],t/l)

payload = dict(problem_id='optimizing-cancer-vaccinations-physiol-01002advs78044', tool='SymPy', verified=True,
               source_sha256='f9c82112e6be8f58285ee0d5483408d632095746dfe8b780fafee57c651b4796', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
