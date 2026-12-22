# PMC12814515 · Eqs. (1)–(6), Table 5, Discussion and Conclusions
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


rows = [
    (50, 38, 9, 3, '11.44, 8.17', '9.81'),
    (100, 76, 22, 2, '10.84, 8.32', '9.58'),
    (200, 151, 45, 4, '9.99, 9.03, 6.14', '8.39'),
    (300, 209, 86, 5, '11.29, 8.33', '9.81'),
    (400, 220, 154, 26, '10.73, 9.62', '10.18'),
    (500, 306, 183, 11, '11.44, 11.12', '11.28'),
    (600, 305, 243, 52, '12.46, 7.95', '10.21'),
    (700, 491, 201, 8, '12.65, 7.39, 4.75', '8.26'),
    (800, 317, 355, 128, '12.14, 9.58, 6.52', '9.42'),
    (900, 431, 375, 94, '11.16, 9.15, 8.72', '9.68'),
    (1000, 556, 346, 98, '13.78, 10.47', '12.12'),
    (1100, 960, 137, 3, '16.03', '16.03'),
    (1200, 464, 426, 310, '13.26, 10.37', '11.82'),
    (1300, 398, 448, 454, '12.06, 11.94, 5.96', '9.99'),
    (1400, 405, 499, 496, '11.97, 11.76, 8.68', '10.81'),
    (1500, 706, 423, 371, '14.58', '14.58'),
    (1600, 547, 448, 605, '14.49, 6.72', '10.60'),
    (1700, 572, 576, 552, '14.47, 11.06', '12.77'),
    (1800, 621, 719, 460, '14.34, 11.63', '12.98'),
    (1900, 1107, 535, 258, '14.46, 9.16', '11.81'),
    (2000, 714, 900, 386, '15.22, 11.42', '13.32'),
]
eff, med = {}, {}
for n,inside,surface,outside,sizes,reported in rows:
    test('mass '+str(n),inside+surface+outside==n)
    eff[n]=Q(100*inside,n)
    a=sorted(map(Q,sizes.split(',')))
    med[n]=(a[len(a)//2]+a[(len(a)-1)//2])/2
    test('within rounding tolerance of mean '+str(n),abs(sum(a)/len(a)-Q(reported))<Q(1,100),med[n])
test('maximum',max(eff,key=eff.get)==1100,eff[1100])
test('reported middle range violated',eff[400]<Q('61.2'))
test('surface percent',Q(346,1000)*100==Q('34.6'))
test('median at 200',med[200]==Q('9.03'))
test('chain ratios', [Q(200,n) for n in (200,400)]==[1,Q(1,2)])
front=[n for n in eff if not any(eff[m]>=eff[n] and med[m]<=med[n] and (eff[m]>eff[n] or med[m]<med[n]) for m in eff)]
test('nondominated', set(front)=={200,100,1100,700},front)


payload = dict(problem_id='molecular-interactions-nanocarrier-des-acsjpcb5c06860', source_xml_sha256='5be704ee75d2c68d1ed02b4ffc9243d4911917d69d859c3723893996eeb7334c',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
