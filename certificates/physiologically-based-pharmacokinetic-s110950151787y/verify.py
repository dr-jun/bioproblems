"""Algebraic verification. Fig. 2, Eqs. (1)–(9), fitted rates and response profile"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

z,q,g,b,k,l,A,Qe,V,X,Y,Ce,C1=s.symbols('z q g b k l A Qe V X Y Ce C1',positive=True)
M=s.Matrix([[-q-g,b/V,0],[g*V,-b-k,l],[0,k,-l]])
v=(z*s.eye(3)-M).inv()*s.Matrix([q,0,0])
H=s.factor(v[1]+v[2])
N=z+k+l
D=(z+q+g)*(z**2+(b+k+l)*z+b*l)-g*b*(z+l)
zero('total_transfer',H-g*V*q*N/D)
zero('inverse_division',D/N-(z**2+(q+g+b)*z+q*b-b*k+b*k*(k+l-q)/N))
zero('hidden_pole',D.subs(z,-k-l)-b*k*(k+l-q))
zero('precursor',v[1]-g*V*q*(z+l)/D)
zero('deep',v[2]-g*V*q*k/D)
zero('auc_ratio',H.subs(z,0)-g*V*(k+l)/(b*l))
zero('mean_delay',(-s.diff(v[2],z)/v[2]+s.diff(v[1],z)/v[1]).subs(z,0)-1/l)
zero('balance',(s.Matrix([[V,1,1]])*M*s.Matrix([Ce,X,Y]))[0]+V*q*C1-V*q*(C1-Ce))
zero('misprint',Q('0.00000485')-Q('0.0000320')+Q('0.00002715'))
zero('volumes',A*l/(k+l)+A*k/(k+l)-A)

out = dict(problem_id='physiologically-based-pharmacokinetic-s110950151787y', tool='SymPy', checks=checks, verified=True,
           source_sha256='b100e078fa7b673175aaed663a9ccb5299e58ea05ef4633dd9c46f3770de73a2', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
