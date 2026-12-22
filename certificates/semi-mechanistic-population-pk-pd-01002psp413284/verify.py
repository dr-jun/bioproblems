# PMC11919261 · Model development, hematopoiesis feedback and MDS crowding equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC11919261/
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

S,M,R1,N1,P1,T,G,A,B,q,z,p,f,k,h=s.symbols('S M R1 N1 P1 T G A B q z p f k h',positive=True)
total=S+M+R1+N1+P1
def crowd(u):
    return (u/T)**G
check('baseline',crowd(T),1)
check('matched rearrangement',crowd(total.subs({S:S+q,M:M-q},simultaneous=True))-crowd(total))
check('crowd slope',s.diff(crowd(total),M),G*crowd(total)/total)
check('shared elasticity',sum(x*s.diff(crowd(total),x) for x in (S,M,R1,N1,P1)),G*crowd(total))
check('decrease alone insufficient',crowd(5-1+2).subs({G:2,T:5}),R(36,25))
check('offset equality',crowd(5-1+1).subs({G:2,T:5}),1)
check('reduction if uncompensated',crowd(5-1).subs({G:2,T:5}),R(16,25))
check('blast proxy constraint',s.det(s.Matrix([[1,1,1,1,1],[0,1,0,0,0],[1,0,-1,0,0],[0,0,1,-1,0],[0,0,0,1,-1]]))**2,16)
check('normal loss difference',((1+p)*k-f*h-q)-(k-h-q),p*k+(1-f)*h)
check('lineage feedback',s.diff((B/A)**G,A)*A,-G*(B/A)**G)

payload = dict(problem_id='semi-mechanistic-population-pk-pd-01002psp413284', tool='SymPy', verified=True,
               source_sha256='c0f5050519e7489a8a591cf41e178c237e462a18b13bdcc156185148b361578d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
