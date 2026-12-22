# PMC7900093 · Eqs. (1)–(7), no-flux conditions and asymptotic comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC7900093/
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

N,E,F,a,b,m,g,k,J,D,v,x,u=s.symbols('N E F a b m g k J D v x u',positive=True)
T=a*N+b*E
P=F*(1-T)+g*N-m*N*T
Q=m*N+a*N*(m*N+F)
S=F+g*N-m*N*T
check('tip difference',P-S,-T*F)
check('combined balance',P+Q,(1-b*E)*(F+m*N)+g*N)
check('zero flux branch',Q.subs({a:0,F:0}),m*N)
check('positive movement discrepancy',(Q-k*J).subs({a:0,J:v*N}),N*(m-k*v))
prof=s.exp(v*x/D)
check('no flux test',D*prof.diff(x)-v*prof)
check('no flux curvature',D*prof.diff(x,2)-v*prof.diff(x))
n=s.Function("n")(x); z=s.Function("z")(x); j=s.Function("j")(x)
check("gradient correction by parts",s.diff((1-a*n-b*z)*j,x),(1-a*n-b*z)*j.diff(x)-(a*n.diff(x)+b*z.diff(x))*j)
check('gradient correction',(D*u-v*N)**2-(v*N)**2,D*u*(D*u-2*v*N))
check('negative diffusion example',(D*(1-T)).subs({D:1,a:1,N:2,b:0}),-1)

payload = dict(problem_id='comparative-continuum-angiogenesis-mod-0028502101570w', tool='SymPy', verified=True,
               source_sha256='28ecb99710b3664378ed70aa24fca43416701ce0943d56111e2545f61730e7a6', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
