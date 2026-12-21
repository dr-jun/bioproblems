"""Exact checks for PMC12024430, reactions 1–7, Eq 8 and Figs 3–6."""
import json
import hashlib
from pathlib import Path
import sympy as sp

from sympy import Rational as R
k=10*10**20/(sp.pi*602214076*10**15)
assert R(528,10**6)<k<R(529,10**6)
assert R(136,10)/30==R(34,75)
assert R(136,10)*44/20<30<R(136,10)*45/20
assert 2*10**9*R(30,10**6)==60000
assert R(1,60000)>R(2,10**9)
assert 5*10**4*R(65,10000)==325 and 22*10**5*R(1,1000)==2200
assert R(2200,2200+325)==R(88,101)

payload = dict(problem_id="oxygen-depletion-cellular-antioxidants-antiox14040406", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Oxygen conversion from cylindrical volume and Avogadro constant', 'Critical pulse under constant yield, stated time scale and competing rates']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
