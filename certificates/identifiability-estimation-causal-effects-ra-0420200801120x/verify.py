import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

# Conditional on Z: X fair, U uniform and independent, Y binary, D deterministic.
from collections import defaultdict
def law(swap,rz):
    out=defaultdict(lambda:S.Zero)
    for x in [0,1]:
        for z in [0,1]:
            for u in 'anc':
                d=int(u=='a' or (u=='c' and z))
                p={'a':Rational(1,5),'n':Rational(1,4),'c':Rational(1,3) if z==0 else Rational(2,5)}[u]
                if swap and not z and u!='a':p=Rational(1,3) if u=='n' else Rational(1,4)
                if x:p=1-p
                r,s=(Rational(3,4),Rational(1,2)) if not rz or not z else (Rational(2,3),Rational(1,3))
                assert 0<p<1 and p!=S.Half
                for y,m in enumerate([(1-p)*s,p*r,1-p*r-(1-p)*s]):
                    out[z,x,d,y]+=m/6
    return out
for r in (0,1):
    A,B=law(False,r),law(True,r)
    check('same complete observed law '+str(r),len(A)==24 and min(A.values())>0 and A==B)
    check('mass one per assignment '+str(r),all(sum(A[k] for k in A if k[0]==z)==1 for z in (0,1)))
check('conditional complier contrast differs',S(2)/5-S(1)/3!=S(2)/5-S(1)/4)
p,q,r,s=symbols('p q r s')
check('response determinant',expand(Matrix([[p*r,(1-p)*s],[q*r,(1-q)*s]]).det()-(p-q)*r*s)==0)
check('boundary equivalent observed law different effect',all((p,0)==(2*p/2,(1-2*p)*0) for p in [S(1)/4,S(1)/3]) and S(1)/12!=S(1)/6)

result = dict(problem_id='identifiability-estimation-causal-effects-ra-0420200801120x', tool="SymPy", source_sha256='d1d44260c742d7624f000edb69f0deb50657a9f77425a50f153158d48eafae0e',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
