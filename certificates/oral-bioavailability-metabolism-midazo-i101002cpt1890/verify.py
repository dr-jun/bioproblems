import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

f,W,V,k,l,g,D,r,t=symbols('f W V k l g D r t',positive=True)
od=f/(1-f)
check('printed transform',simplify(od/(1+od)-f)==0)
Fe=od*exp(t)/(1+od*exp(t))
check('individual logit',simplify(diff(Fe,t)-Fe*(1-Fe))==0)
check('inverse',simplify(Fe/(1-Fe)-od*exp(t))==0)
check('fixed example',simplify(Fe.subs({f:S(33)/50,t:log(2)})-S(66)/83)==0)
check('rate weight power',S(92)/100-S(116)/100==-S(6)/25)
check('per kg clearance',S(92)/100-1==-S(2)/25)
P=f*D/k
M=g*k*P/l
G=r*l*M/V
check('first integral',simplify(M-g*f*D/l)==0)
check('second integral',simplify(G-r*g*f*D/V)==0)
check('same first exposure',simplify(M.subs({g:g/2,l:l/2},simultaneous=True)-M)==0)
check('same second exposure',simplify(G.subs({g:g/2,V:V/2},simultaneous=True)-G)==0)
check('last window denominator',S(4)/S('50.4')!=S(1)/10)
check('follow-up subsets',32<43 and 29<38 and 22<43)

result = dict(problem_id='oral-bioavailability-metabolism-midazo-i101002cpt1890', tool="SymPy", source_sha256='0bbebc40a39cb8bcd5670ead1abb12522ae5512833000cfbc7ea1bfcad809a06',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
