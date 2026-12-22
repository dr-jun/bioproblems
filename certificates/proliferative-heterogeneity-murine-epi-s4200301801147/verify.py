"""Reproducible checks for PMC6123670 · Methods, Ts and Tc quantification, cell cycle equations, Fig. 2e–i."""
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


q,r=s.symbols('q r',positive=True)
S=3/q
C=14+S*r
zero('exit inverse',3/S-q)
zero('cycle inverse',(C-14)/S-r)
zero('Jacobian',s.det(s.Matrix([S,C]).jacobian([q,r]))+9/q**3)
zero('physical feasibility margin',q*(C-S)-(14*q-3*(1-r)))
zero('first interval',S.subs(q,Q(15,37))-Q(74,10))
zero('second interval',C.subs({q:Q(15,37),r:Q(30,37)})-20)
check('numerical impossibility',s.sqrt(3)>1)
check('double-labelling gap',Q(74,10)<20-Q(74,10)<14<40-Q(74,10))
check('example integer fractions',Q(150,370)==Q(15,37) and Q(450,555)==Q(30,37))
zero('averaging mismatch',(3/Q(1,2)+3)/2-3/Q(3,4)-Q(1,2))


payload = dict(problem_id='proliferative-heterogeneity-murine-epi-s4200301801147', source_xml_sha256='c183c1f7ceb2e5f514f1bf589435efa668437c2ec578c8d5f0840fec9a421468',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
