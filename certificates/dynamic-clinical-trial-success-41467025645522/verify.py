import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

# Source Data Fig 2, rows 5:19 columns B:I, rates multiplied by 10000
# PMC12572394.1/41467_2025_64552_MOESM4_ESM.xlsx SHA256 ba7fc3b1f85533aae5d4ae0b7395e297bfd7454aee8266df766c3033f165554b
rows=[[1372, 6977, 3605, 5453, 2437, 7732, 5058, 6230], [1176, 6938, 3298, 5141, 1941, 7329, 4469, 5928], [999, 6577, 3127, 4857, 1552, 6774, 4142, 5531], [800, 6380, 2842, 4411, 1293, 6386, 3873, 5227], [655, 5941, 2645, 4169, 1120, 6024, 3770, 4930], [570, 5688, 2432, 4123, 1041, 5817, 3623, 4938], [552, 5576, 2412, 4104, 1071, 5684, 3689, 5106], [496, 5420, 2337, 3919, 1009, 5574, 3653, 4953], [488, 5282, 2326, 3976, 994, 5404, 3677, 5000], [481, 5135, 2313, 4052, 1040, 5334, 3801, 5132], [490, 5057, 2386, 4058, 1063, 5300, 3945, 5085], [511, 5042, 2378, 4258, 1173, 5396, 4032, 5392], [547, 5113, 2468, 4336, 1298, 5617, 4179, 5528], [532, 5081, 2532, 4139, 1269, 5540, 4374, 5235], [493, 4942, 2520, 3957, 1131, 5365, 4239, 4972]]
check('all 15 calendar windows',len(rows)==15 and all(len(row)==8 for row in rows))
for j in [0,4]:
    rates=[]
    e=S.Half
    for k,row in enumerate(rows):
        o,a,b,c=row[j:j+4]
        check(f'rounding bands {2001+k} col {j}',(a-e)*(b-e)*(c-e)<=(o+e)*10**8 and (a+e)*(b+e)*(c+e)>=(o-e)*10**8)
        rates.append(o)
    check('phase 2 minimum '+str(j),all(r[j+2]<min(r[j+1],r[j+3]) for r in rows))
    check('trough and recent reversal '+str(j),rates.index(min(rates))==(9 if not j else 8) and rates[-3]>rates[-2]>rates[-1]>min(rates))
check('entity rate above program',all(row[4]>row[0] for row in rows))
check('transition linkage counterexample',Rational(1,2)**3!=Rational(1,2))
x,y,z,t=symbols('x y z t',positive=True)
check('linked cohort identity',simplify(y/x*z/y*t/z-t/x)==0)

result = dict(problem_id='dynamic-clinical-trial-success-41467025645522', tool="SymPy", source_sha256='35e588029188725514f25cf384b7e02f0720f37db3b24f6d50adf2a69104eee9',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
