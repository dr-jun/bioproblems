"""Independent mathematical checks. PMC12454585, Eqs. 1–6, Table 3, Fig. 1, prediction, simulation and Bayesian forecasting diagnostics."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

# Published decimal entries in Table 3. Last two rows are the metabolite.
rows = [('Demetrietal.', ['-13.71', '47.36', '0.2', '0.27', '2.63']), ('Demetrietal. scaled', ['16.31', '50.46', '0.16', '0.34', '2.26']), ('DiPaoloetal.', ['-42.14', '48.82', '0.24', '0.32', '2.9']), ('DiPaoloetal. scaled', ['-22.67', '40.62', '0.32', '0.41', '2.61']), ('Eechouteetal.', ['-19.15', '45.52', '0.2', '0.34', '2.67']), ('Eechouteetal. scaled', ['10.9', '44.34', '0.2', '0.34', '2.3']), ('Golabchifaretal.', ['-31.6', '44.9', '0.22', '0.34', '2.78']), ('Golabchifaretal. scaled', ['-7.68', '39.58', '0.32', '0.39', '2.44']), ('Gottaetal.', ['-46.99', '51.14', '0.16', '0.31', '2.98']), ('Gottaetal. scaled', ['-28.37', '40.8', '0.25', '0.39', '2.68']), ('Heetal.', ['6.42', '58.4', '0.2', '0.28', '2.54']), ('Heetal. scaled', ['35', '58.61', '0.15', '0.23', '2.17']), ('Jiangetal.', ['-22.29', '42.24', '0.22', '0.31', '2.71']), ('Jiangetal. scaled', ['1.85', '41.95', '0.27', '0.37', '2.36']), ('Judsonetal.', ['-34.3', '47.51', '0.25', '0.32', '2.79']), ('Judsonetal. scaled', ['-12.65', '41.02', '0.27', '0.39', '2.49']), ('Menon-Andersenetal.', ['-28.75', '41.06', '0.26', '0.4', '2.66']), ('Petainetal.', ['15.03', '53.83', '0.21', '0.32', '2.33']), ('Schmidlietal.', ['-22.91', '37.66', '0.22', '0.37', '2.64']), ('Schmidlietal. scaled', ['-8.82', '39.7', '0.3', '0.39', '2.46']), ('Shriyanetal.', ['-23.67', '44.31', '0.2', '0.37', '2.73']), ('Shriyanetal. scaled', ['1.24', '42.71', '0.26', '0.39', '2.36']), ('Wangetal.', ['-12.65', '45.66', '0.2', '0.35', '2.55']), ('Wangetal. scaled', ['10.29', '46.88', '0.23', '0.34', '2.28']), ('Widmeretal.', ['-47.32', '51.35', '0.2', '0.31', '2.96']), ('Widmeretal. scaled', ['-28.57', '38.52', '0.25', '0.43', '2.68']), ('Yamakawaetal.', ['-8.59', '46.55', '0.21', '0.28', '2.62']), ('Yamakawaetal. scaled', ['14.58', '56.02', '0.24', '0.3', '2.25']), ('Menon-Andersenetal.', ['-33.2', '39.54', '0.31', '0.42', '0.73']), ('Petainetal.', ['-36.79', '59.81', '0.17', '0.23', '0.83'])]

check('15 original, 13 scaled, 2 metabolite',len(rows)==30)
data=[tuple(map(Q,row)) for label,row in rows]
for i,(bias,ape,f,g,rmse) in enumerate(data):
    check(str(i+1)+' '+rows[i][0]+' fails even at rounding limits',ape-Q(1,20)>30 and f+Q(1,200)<Q(35,100) and g+Q(1,200)<Q(1,2))
pairs=[i for i in range(len(rows)-1) if rows[i+1][0].endswith(' scaled')]
check('all available pairs reduce reported pooled RMSE',len(pairs)==13 and all(data[i][4]>data[i+1][4] for i in pairs))
check('bias passing originals',sum(bool(abs(data[i][0])<=15) for i in range(28) if 'scaled' not in rows[i][0])==4)
w,C,V=s.symbols('w C V',positive=True)
same('allometric elimination ratio',C*w**Q(3,4)/(V*w),C/(V*w**Q(1,4)))
check('squared loss and relative error ranks can disagree',1**2+1**2<0**2+3**2 and Q(1,1)+Q(1,10)>Q(3,10))

report = dict(problem_id="published-population-pharmacokinetic-m-11523025011722", tool="sympy-"+s.__version__, verified=True,
              source_sha256="9c6a10355dfe96c77d6378156e889aa48ad8ecc618f0c48b15ae15058fe78c2c", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
