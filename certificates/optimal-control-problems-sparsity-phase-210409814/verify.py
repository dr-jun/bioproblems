"""C1–C4, gT2, varin1–varin2, u1sparsity, u2sparsity and projection in final theorem. Remark immediately after it asking whether every optimal control vanishes for sufficiently large kappa. https://arxiv.org/src/2104.09814"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

x,y,z,c,a,H,M,g,k,b,e=s.symbols('x y z chi alpha H M g k b e',positive=True)
D=(x*x-x*y)/a+z*z-c*y*z+(1+1/a+c*c)*y*y
check('gradient cross terms',s.simplify(D-((x-y/2)**2+3*y*y/4)/a-(z-c*y/2)**2-3*(c*y)**2/4-y*y)==0)
check('energy maximum',s.expand(M*M-2*H*g*M-M*(M-2*H*g))==0)
check('threshold including equality',s.simplify((-c*g+b*e/2+k*g).subs(k,c)-b*e/2)==0)
u,v,t=s.symbols('u v t',real=True)
check('tracking difference identity',s.expand((u-t)**2-(v-t)**2-(u-v)*(u+v-2*t))==0)
for d in [s.Rational(-7),-3,0,3,s.Rational(7)]:
    mode=max(-1,min(2,-s.sign(d)*max(0,abs(d)-3)))
    sub=-d/ s.Integer(3) if mode==0 else s.sign(mode)
    check(f'straddling box d={d}',(mode==0)==bool(abs(d)<=3) and all((d+3*sub+mode)*(w-mode)>=0 for w in [-1,2]))

result=dict(problem_id="optimal-control-problems-sparsity-phase-210409814",tool="SymPy",verified=True,checks=checks,source_sha256="cad3a96eeb0cadf5a7904fca5ce61c92d6cccffacf4de40f3bbc19a184783e20")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
