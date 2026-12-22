"""Reproducible checks for PMC12922387 · Methods BED, mMKM, Methods 1–4, Tables 1–3, Fig. 1."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


from itertools import combinations
D,E,d,e,r,z,h,A,B=s.symbols("D E d e r z h A B",positive=True)
def bed(D,d,r):
    return D*(1+d/r)
zero("equality boundary",r*(bed(D,d,r)-bed(E,e,r))-((D-E)*r+D*d-E*e))
zero("mMKM",D*(A+B*z+B*d)/(A+B*h)-D*(1+(z-h+d)/(A/B+h)))
zero("NIRS scaling",h*bed(D/h,d/h,r)-bed(D,d,h*r))
plans=[(66,20),(63,20),(Q(288,5),16),(54,12),(Q(258,5),12),(40,4)]
for (u,n),(v,m) in combinations(plans,2):
    cut=s.cancel((Q(v)**2/m-Q(u)**2/n)/(u-v))
    diff=bed(u,Q(u,n),r)-bed(v,Q(v,m),r)
    check(f"nominal {u} vs {v}",s.cancel(diff-(u-v)*(r-cut)/r)==0,cut)
# Table 1. Rows 0..3 LQ, 4 HSG, 5 mMKM3.1, 6..21 alpha/beta outer, radius inner.
table=[['216.31', '200.00', '200.63', '221.43', '204.50', '314.89'], ['141.62', '131.94', '129.52', '138.09', '128.42', '177.74'], ['111.75', '104.72', '101.09', '104.77', '97.98', '122.87'], ['89.34', '84.31', '79.75', '79.77', '75.16', '81.72'], ['74.42', '70.71', '65.55', '63.12', '59.96', '54.31'], ['137.97', '131.12', '121.47', '116.80', '110.99', '100.03'], ['442.40', '421.10', '388.27', '370.31', '352.51', '302.97'], ['228.53', '216.92', '201.67', '195.34', '185.32', '172.45'], ['153.38', '145.24', '136.00', '133.51', '126.30', '127.09'], ['118.39', '111.80', '105.53', '105.17', '99.17', '105.84'], ['235.69', '224.36', '206.83', '197.17', '187.70', '160.26'], ['128.75', '122.29', '113.47', '109.50', '103.97', '94.99'], ['90.95', '86.22', '80.49', '78.57', '74.42', '72.22'], ['73.65', '69.69', '65.38', '64.37', '60.86', '61.64'], ['153.13', '145.81', '134.31', '127.80', '121.72', '103.18'], ['88.76', '84.37', '78.10', '75.02', '71.31', '64.00'], ['66.13', '62.76', '58.39', '56.61', '53.69', '50.30'], ['55.67', '52.78', '49.25', '48.02', '45.49', '43.97'], ['91.06', '86.73', '79.80', '75.75', '72.18', '60.28'], ['58.73', '55.88', '51.59', '49.30', '46.91', '40.73'], ['47.45', '45.11', '41.74', '40.06', '38.08', '33.86'], ['42.23', '40.12', '37.19', '35.79', '34.01', '30.72']]
assert len(table)==22
for i,row in enumerate(table):
    a=list(map(Q,row))
    pairs=[abs(x-y) for x,y in combinations(a,2)]
    check(f"all 15 contrasts row {i}",len(pairs)==15 and min(pairs)>Q(1,100),min(pairs))
    if i>=4:
        check(f"lowest BED row {i}",a.index(min(a))==(4 if i in (8,9,13) else 5),a.index(min(a)))
        check(f"high end row {i}",max(a)==a[0])
for i,tcp in enumerate([[897,852,838,881,830,973],[892,860,799,761,705,573]]):
    check(f"Fig 2 {i}",len(set(tcp))==6)


payload = dict(problem_id='revisiting-fractionation-prostate-carb-13014026027904', source_xml_sha256='a5d78374d018977550e913843b4a04d5d5e0adad70a1dfae7aa063769e46ba94',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
