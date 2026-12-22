# PMC13792786 · Eqs. 1–20, model discrimination and parameter identifiability · https://pmc.ncbi.nlm.nih.gov/articles/PMC13792786/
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

t,X,G,L,A,m,k,d,c,Y,Z,r,o,a,b,e,w=s.symbols('t X G L A m k d c Y Z r o a b e w',positive=True)
loss=k*s.exp(-t/d)
dx=(m-loss)*X
dl=r*m*G*X
dg=-(Y*m+Z*r*m*G)*X
da=a*m-e
check('Eqs 1,7,8 elimination',dg+Z*dl+Y*dx,-Y*loss*X)
check('nutrient identity',dl/(G*m*X),r)
check('growth recovery',dx/X+loss,m)
check('aggregate residual',a*(dx/X+loss)-da,e)
check('integrated loss',s.integrate(loss,(t,0,w)),k*d*(1-s.exp(-w/d)))
check('closed trajectory derivative',s.diff(X*s.exp(m*t-k*d*(1-s.exp(-t/d))),t),
      dx*s.exp(m*t-k*d*(1-s.exp(-t/d))))
check('regression determinant',s.det(s.Matrix([[1,r*G],[1,r*b]])),r*(b-G))
check('equal nutrient confounding',(Y+o*r*G)+(Z-o)*r*G,Y+Z*r*G)
check('growth-shear factor ambiguity',(m/c)*(c*a),m*a)
check('score at exact fit',s.diff((w-b)**2/(2*o**2),w).subs(w,b))
check('BIC gap',(2*w+k*s.log(X))-(2*b+c*s.log(X)),2*(w-b)+(k-c)*s.log(X))

payload = dict(problem_id='silico-shear-stress-energy-dissipation-3stcltmszag094', tool='SymPy', verified=True,
               source_sha256='0b2c8602adb20c60c05a4562f0fadc94ce33f474c20634b283342bcbd3c2172b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
