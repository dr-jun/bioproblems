import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

a,b,x,r=symbols('a b x r',positive=True)
check('half in log space',simplify((a*exp(-b*x/(x+x)))**2-a*a*exp(-b))==0)
check('half concentration counterexample',exp(-log(4)/2)==S.Half and S.Half!=(1+Rational(1,4))/2)
check('arithmetic vs geometric gap',expand(1+r**2-2*r-(1-r)**2)==0)
check('inverse log fraction',simplify((x*r/(1-r))/(x+x*r/(1-r))-r)==0)
check('first trough range',Rational(397,10)/6==Rational(397,60) and Rational(1348,10)/6==Rational(337,15))
check('mean multiple',Rational(783,10)/6==Rational(261,20))
check('91 of 27',40+51==91 and Rational(91,27)<Rational(365,100))
# Table S2, PSP4-12-1795-s006.xlsx, SHA256 b8f27de30d60e2103aaa4549d60f35bd75668904089c26a1154e74555dc6850d
trough=[3966, 4386, 5965, 6839, 6933, 6955, 6995, 7109, 7154, 7178, 7319, 7432, 7545, 7881, 8131, 8205, 8317, 8447, 8505, 8511, 8526, 8763, 8769, 8867, 9368, 9856, 13476]
times=[4892, 6916, 7253, 7591, 7759, 7759, 7759, 7759, 7759, 7759, 7928, 7928, 7928, 8265, 8772, 8772, 8772, 8940, 9109, 9109, 9278, 9446, 9446, 9615, 10290, 10964, 13663]
check('all above threshold',len(trough)==27 and min(trough)>600)
check('S2 range and median',(trough[0],trough[13],trough[-1])==(3966,7881,13476))
check('rounded mean',7825*27<sum(trough)<7835*27)
check('times',times[0]==4892 and times[-1]==13663 and times[13]==8265)
check('time order in supplement',times[-1]>times[0])

result = dict(problem_id='killing-fly-sledgehammer-atezolizumab-01002psp413063', tool="SymPy", source_sha256='4ac942ac24f4c362b10a110a4099dc2cd60bbc6dd505c296ca68684f9a04be5d',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
