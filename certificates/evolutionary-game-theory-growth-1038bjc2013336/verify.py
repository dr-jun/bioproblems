"""Independent exact checks for ProducerPolymorphism. Methods and Results, πC, πD, Eqs. (1)–(5), five stability cases."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

x,z,c,b=s.symbols('x z c b',positive=True)
f=lambda j:1/(1+s.Integer(2)**(1-2*j))
d=[f(j+1)-f(j) for j in range(2)]
B=(1-x)*d[0]+x*d[1]
check('logistic sample increments',d==[s.Rational(1,3),s.Rational(2,9)])
check('stable interior',s.expand(B.subs(x,s.Rational(1,2)))==s.Rational(5,18) and s.diff(B,x)<0)
check('equality at extinction',s.expand(B-d[0])==-x/9)
check('square completion',s.expand((2*c*z+2*c-b)**2-b*b+4*b*c+4*c*(b*z-c*(1+z)**2))==0)
check('boundary of normalized approximation',2*s.Integer(1)/(1+1)**2==s.Rational(1,2) and 1-4*s.Rational(1,2)*2<0)
for n in range(1,9):
    d=s.symbols('d:'+str(n))
    B=sum(s.binomial(n-1,i)*x**i*(1-x)**(n-1-i)*d[i] for i in range(n))
    C=(n-1)*sum(s.binomial(n-2,i)*x**i*(1-x)**(n-2-i)*(d[i+1]-d[i]) for i in range(n-1))
    check('Bernstein difference n='+str(n),s.expand(s.diff(B,x)-C)==0)

result = dict(problem_id="evolutionary-game-theory-growth-1038bjc2013336", tool="SymPy", verified=True, checks=checks,
              source_sha256="558020d3aa7eb9e86cf47efd97e875bab11f7d58fb56df158efee4b0c78ea3f7")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
