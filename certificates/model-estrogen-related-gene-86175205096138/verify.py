# PMC3573949 · Equilibrium constants and Eqs. 1–24, Figs. 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3573949/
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

# Monomials for all free species and complexes in Eqs. 1-14.
E,H,I,D=s.symbols('E H I D',positive=True)
v=[E,H,I,D]
k=[1]+list(s.symbols('k1:21',positive=True))
Y=E**2/k[1]
d=[Y,Y*H/k[2],Y*H**2/(k[2]*k[3]),Y*I/k[7],Y*I**2/(k[7]*k[8]),Y*I*H/(k[7]*k[13])]
bind=[c/k[j]*D for j,c in enumerate(d,15)]
M=E*H/k[4]
N=E*I/k[9]
all_species=v+[M,N]+d+bind
balance=s.Matrix([E+M+N+2*sum(d+bind),H+M+sum((d[j]+bind[j])*i for j,i in enumerate([0,1,2,0,0,1])),I+N+sum((d[j]+bind[j])*i for j,i in enumerate([0,0,0,1,2,1])),D+sum(bind)])
power=s.Matrix([[c.as_powers_dict().get(z,0) for c in all_species] for z in v])
for i,y in enumerate(balance-power*s.Matrix(all_species)): check('balance '+str(i),y)
J=balance.jacobian(v)*s.diag(*v)
for i,y in enumerate(J-power*s.diag(*all_species)*power.T):check('log Jacobian '+str(i),y)
for j,y in enumerate([k[1]*k[2]/k[4],k[1]*k[2]*k[3]/k[4]**2,k[1]*k[7]/k[9],k[1]*k[7]*k[8]/k[9]**2,k[1]*k[7]*k[13]/(k[4]*k[9]),k[7]*k[13]/k[2]]):
    check('cycle '+str(j),[E*M/d[1],M**2/d[2],E*N/d[3],N**2/d[4],M*N/d[5],d[1]*I/d[5]][j],y)
# Tamoxifen only, unit constants, total inhibitor and DNA both one.
B=1+E**2*(1+I+I**2)
r=E**2*I*(1+I)/B
check('DNA occupied by inhibitor',r,(bind[3]+bind[4]).subs({a:1 for a in k[1:]}).subs(D,1/B))

payload = dict(problem_id='model-estrogen-related-gene-86175205096138', tool='SymPy', verified=True,
               source_sha256='512de0cddb76c8efaf1f15977df31eb6653bf528d579e1d1e0a25b8dc210a64b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
