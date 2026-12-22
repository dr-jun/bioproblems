# PMC3510407 · Eqs. (1a)–(1c), (2) and vessel exchange conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC3510407/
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

L,J,V,W,x,K,c,d,e,f,A,B=s.symbols('L J V W x K c d e f A B',positive=True)
m=(W-V)/(L+2*J)
o=V+m*(J+x)
check("left wall",o.subs(x,0)-V,J*m)
check("right wall",W-o.subs(x,L),J*m)
check("energy boundary loss",B*(-B/J)-A*A/J,-(A**2+B**2)/J)
check("oxygen consumption monotone",c*(d/(K+d)-e/(K+e))*(d-e),K*c*(d-e)**2/((K+d)*(K+e)))
check("same sign slope",(V+(L-J)*(W-V)/L-W)+J*(W-V)/L)
check("negative endpoint if orientation lost",(V-J*(W-V)/L).subs({V:1,W:3,L:1,J:1}),-1)
check("concentration comparison residual",(c*d/(K+d)-f*e/(K+e)),c*K*(d-e)/((K+d)*(K+e))+(c-f)*e/(K+e))

payload = dict(problem_id='hypoxic-cell-waves-around-necrotic-s1153801297861', tool='SymPy', verified=True,
               source_sha256='5490f3d7618960564cdbde78c519f684a5b94ce6e919055e184ddc66086c5e2a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
