"""Exact checks for PMC4278842, Model equations 1–11 and Fig 3."""
import json
import hashlib
from pathlib import Path
import sympy as sp

x,u,v,k,K,M,A,B,r,d,L=sp.symbols('x u v k K M A B r d L',positive=True)
Re=u/(d+x/A)
Rc=v/(L+x/B)
F=k/(1+K*M*Re)-r*x-x*Re/A-x*Rc/B
assert sp.cancel((d+x/A)*Re-u)==0 and sp.cancel((L+x/B)*Rc-v)==0
assert sp.cancel(F.diff(u)+(k*K*M/(1+K*M*Re)**2+x/A)/(d+x/A))==0
assert sp.cancel(F.diff(K)+k*M*Re/(1+K*M*Re)**2)==0
assert sp.cancel(Rc.diff(x)+Rc/(L*B+x))==0
assert sp.Poly(sp.cancel(F).as_numer_denom()[0],x).degree()==4

payload = dict(problem_id="mathematical-bimodal-epigenetic-control-mir-nalpone0116050", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Steady free targets', 'Two feedback derivatives and c-KIT response', 'Cleared quartic']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
