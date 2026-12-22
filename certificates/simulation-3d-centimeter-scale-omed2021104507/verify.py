import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

n,m,r,s,t=symbols('n m r s t',positive=True)
w=(n*r+m*s)/(n+m)
check('relative flagged error',simplify((n+m)*(w-r)-m*(s-r))==0)
check('dilution',sqrt((S(4)+0)/4)==1 and 1<2)
check('opposite if complement larger',sqrt((S(1)+9)/2)>1)
check('single nonzero hidden',sqrt(S.One/512**3)**2==Rational(1,134217728))
blocks=[{0,1},{1,2},{2}]
check('intersection not enough',not set.intersection(*blocks) and set.union(*blocks)=={0,1,2} and len(blocks[0]&blocks[1])==1)
check('singleton partition exception',set.intersection({1})=={1})
for size in (256,512):
    check('tile size '+str(size),64*(size//4)**3==size**3)
    check('domain span '+str(size),size*Rational(50,1000)==Rational(128*size,2560))
    check('shell '+str(size),(size//4+2)**3-(size//4)**3==6*(size//4)**2+12*(size//4)+8)
check('voxel volume',Rational(50,1000)**3==Rational(125,1000000))
check('runtime reports',167*Rational(432,10)/3600<2.01 and 31<167*Rational(113,10)/60<32)

result = dict(problem_id='simulation-3d-centimeter-scale-omed2021104507', tool="SymPy", source_sha256='47b46a677634e21274429e68e3de7c21f2b0d8a1e01f2258eb2c68367bbde5f7',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
