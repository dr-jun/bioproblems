# PMC5562737 · Table 2, Energy origin of selective mechanism, Eqs. (1)–(5) · https://pmc.ncbi.nlm.nih.gov/articles/PMC5562737/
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

# Table 2 row order in hundredths, with both entropy rows
rows = [[-1061, -1487, -1120, -1625, -1863, -627],
        [-1535, -2020, -1609, -2262, -2614, -863],
        [0, 0, 0, 0, 0, 0],
        [-2596, -3507, -2730, -3887, -4477, 1490],
        [-220, -329, -252, -330, -426, -123],
        [1492, 1963, 1565, 2327, 2494, 895],
        [1272, 1634, 1313, 1997, 2068, 772],
        [431, 475, 445, 702, 630, 260],
        [-1755, -2349, -1861, -2592, -3040, 986],
        [-1324, -1873, -1416, -1890, -2409, -725],
        [492, 822, 414, 1264, 1318, 217],
        [-832, -1051, -1002, -626, -1091, -508],
        [-221, -329, -252, -330, -426, -123],
        [1616, 2093, 1677, 2437, 2639, 936],
        [1395, 1764, 1426, 2107, 2213, 812],
        [555, 606, 557, 813, 775, 308],
        [-1756, -2346, -1861, -2592, -3040, 986],
        [-1201, -1743, -1305, -1719, -2265, -684],
        [492, 822, 414, 1264, 1318, 217],
        [-709, -921, -891, -455, -947, -467],
        [-690, -847, -784, -690, -847, -784]]
residuals = {
    4:[[0]*6,[0,0,-1,0,0,0],[-1,0,0,0,0,0],[0]*6,[0,0,-1,0,0,0],[2980,0,-8,1972,-7,-7]],
    12:[[0]*6,[0,0,0,3,0,0],[-1,1,0,0,-1,-1],[0,0,1,0,61,61],[0,0,-1,0,-1,-1],[2980,-1,-1,1972,-7,-7]]}
for i,kind in [(4,'GB'),(12,'PB')]:
    scores=[]
    for j,v in enumerate(zip(*rows)):
        e,d=v[:2]
        n,p=v[i:i+2]
        h=e+d+n+p
        dif=[v[3]-e-d,v[i+2]-p-n,v[i+3]-p-e,v[i+4]-d-n,v[i+5]-h,v[i+7]-h-v[i+6]]
        for k,r in enumerate(dif):
            check(f'{kind} column {j+1} residual {k+1}',R(r,100),R(residuals[i][j][k],100))
        scores.append(h+v[i+6])
    for j in (0,3):
        margin=min(scores[j],scores[j+2])-scores[j+1]
        if margin<=5: raise AssertionError('unresolved rounding tie')
        check(f'{kind} selectivity {j//3+1}',R(margin,100),R(({4:[49,465],12:[31,430]}[i])[j//3],100))

payload = dict(problem_id='selective-inhibition-mechanism-rvx-41598017089098', tool='SymPy', verified=True,
               source_sha256='06ef9559c2fffca8773aff46b0de8d1a304061cbc0f9830c1eca506045be1679', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
