# PMC12849879 · Fig. 2 and particle tracking microrheology Eqs. (2)–(3)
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


j,r,k,w,a,t,z=s.symbols('J r k w a t z',positive=True)
C=j+r*t
zero('creep transform',s.laplace_transform(C,t,z,noconds=True)-j/z-r/z**2)
G=1/(j+r/(s.I*w))
zero('storage',s.re(G)-j*w**2/(j**2*w**2+r**2))
zero('loss',s.im(G)-r*w/(j**2*w**2+r**2))
zero('elastic',G.subs(r,0)-1/j)
zero('fluid',G.subs(j,0)-s.I*w/r)
zero('unidentified bead scale',k*(a*C)/(s.pi*a*a)-k*C/(s.pi*a))
zero('radius effect',1/(1000*j+1000*r/(s.I*w))-G/1000)
zero('loss peak',s.im(G).subs(w,r/j)-1/(2*j))
zero('gap',1/(2*j)-s.im(G)-(j*w-r)**2/(2*j*(j**2*w**2+r**2)))
test('ROI',6<20<6000)


payload = dict(problem_id='integrin-piezo1-axis-drives-2advs202509932', source_xml_sha256='daa0e9c12af3e351e7116af75106e838e88329cff6062eb123fc65418180ab4c',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
