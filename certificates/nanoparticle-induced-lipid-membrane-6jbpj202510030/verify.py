# PMC13862823 · Eqs. (1)–(11), Surface adsorption isotherms and endocytosis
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


a,b,n,h,sig,x,t,s0,S,A,tau,q=s.symbols('a b n h sig x t s0 S A tau q', positive=True)
G=b*sig-a*(1-sig)*(n-h*sig)
zero('depletion curvature',s.diff(G,sig,2)+2*a*h)
zero('positive slope decomposition',s.diff(G,sig)-b-a*((n-h*sig)+h*(1-sig)))
zero('zero coverage',G.subs(sig,0)+a*n)
zero('depleted boundary',G.subs(sig,n/h)-b*n/h)
zero('full boundary',G.subs(sig,1)-b)
z=S/(A+(S/s0-A)*s.exp(-t/tau))
zero('fixed area solution',s.diff(z,t)-z**2/(S*tau)*(S/z-A))
zero('initial area',z.subs(t,0)-s0)
zero('moving area term',s.diff(S/s0-1,S)*q+s.diff(S/s0-1,s0)*(s0*q/S+s0**2/(S*tau)*(S/s0-A))+(S/s0-A)/tau)
zero('90 percent residual', (S/(A+(S/s0-A)*A/(A+9*S/s0))-S/A)-(s0-S/A)/10)


payload = dict(problem_id='nanoparticle-induced-lipid-membrane-6jbpj202510030', source_xml_sha256='f7310dfc8d63683de2fcafd11ab26469ac02bca0531602c9cf6240ece6a212ad',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
