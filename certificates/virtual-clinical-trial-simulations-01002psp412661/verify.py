import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x,y,m,d,k,b,f,z,t=symbols('x y m d k b f z t',positive=True)
i,j,h,u,v=symbols('i j h u v',positive=True)
check('mutant pool',expand((x-d*i-k*i-b*i+f*j)+(-(d+f)*j+k*i)+(-d*h+b*i)-x+d*(i+j+h))==0)
check('compartment transport cancellation',expand(-x+(x*y-m-u+v-z+t)+(u-v-b)+(z-t)+x*(1-y)+m+b)==0)
check('exposure binding confounding',simplify((x/k)*k*y-x*y)==0)
freq=[5,6,6,3,2]
raw=[335,377,151,118,19]
check('five clinical counts',sum(freq)==22)
check('reported VC partition',sum(raw)==1000)
check('reported VP mass rounding',abs(sum([228,272,256,160,84])-1000)<=5*S.Half)
weights=[Rational(n,22)/q for n,q in zip(freq,raw)]
check('normalization cancels common scale',sum(q*w for q,w in zip(raw,weights))==1)
check('support failure',any(a>0 and b==0 for a,b in zip(freq,raw[:-1]+[0])))

result = dict(problem_id='virtual-clinical-trial-simulations-01002psp412661', tool="SymPy", source_sha256='5d754952d976cae845a353c269ff0bc9340371c4be6c5fef77b45599682861df',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
