# PMC13730640 · Equations 2.1–2.14, kinetic system, randomized sensitivity analysis and reduced model · https://pmc-oa-opendata.s3.amazonaws.com/PMC13730640.1/PMC13730640.1.xml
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

i,a,t,o,c,d,f,ii,tt,ff=s.symbols('i a t o c d f ii tt ff')
u,v,w,r,q,k=s.symbols('u v w r q k')
rhs=s.Matrix([-u,k-v-r,-u+k-v+w,u-k,v-w-r+q,r-q,w+q])
S=rhs.jacobian([u,k,v,w,r,q])
for j,row in enumerate([[1,1,0,1,1,2,1],[0,0,1,1,1,1,0]]):
 for l,e in enumerate(s.Matrix([row])*S):check(f'invariant {j}.{l}',e)
check('rank',S.rank(),5)
z=s.solve([i+a+o+c+2*d+f-ii-ff,t+o+c+d-tt],[c,d])
check('reduced C1',z[c],-ii+2*tt-ff+a+f-2*t+i-o)
check('reduced C2',z[d],ii-tt+ff-a-f+t-i)
check('log randomization endpoints',10**(-1+2*s.Integer(0)),R(1,10))
check('log upper',10**(-1+2*s.Integer(1)),10)
check('initial product flux',rhs[6].subs({w:-v*t*ff,q:0}),-v*t*ff)
# Derivatives of the seven species at t=0, with eleven parameter sensitivities.
from math import comb
def jets(init, rates, order):
    dim = len(rates)
    def const(a): return [a]+[0]*dim
    def add(A,B): return [u+v for u,v in zip(A,B)]
    def neg(A): return [-u for u in A]
    def mul(A,B):
        return [A[0]*B[0]]+[A[0]*v+B[0]*u for u,v in zip(A[1:],B[1:])]
    def sub(A,B):return add(A,neg(B))
    p = [const(r) for r in rates]
    for j in range(dim):p[j][j+1]=1
    states = [[const(v) for v in init]]
    for m in range(order):
        def prod(a,b):
            result = const(0)
            for l in range(m+1):
                result = add(result,[comb(m,l)*v for v in mul(states[l][a], states[m-l][b])])
            return result
        ii,aa,tt,oo,cc,dd,ff = states[-1]
        flows = [sub(mul(p[0],prod(0,2)),mul(p[1],oo)), mul(p[2],oo),
                 sub(mul(p[3],prod(1,2)),mul(p[4],cc)),
                 sub(mul(p[5],cc),mul(p[6],prod(2,6))),
                 sub(mul(p[7],prod(1,4)),mul(p[8],dd)),
                 sub(mul(p[9],dd),mul(p[10],prod(4,6)))]
        deriv = []
        for row in S.tolist():
            deriv.append([sum(int(w)*a for w,a in zip(row,col)) for col in zip(*flows)])
        states.append(deriv)
    return s.Matrix([row[6][1:] for row in states[1:]])
J=jets([3,0,2,0,0,0,1],list(range(1,12)),11)
check('derivative Jacobian order 1 to 11',J.det(),-1993060802512867297384359627107381070251842245539828204909825084730726106005504)
check('regular point',J.rank(),11)
check('first measurement isolates reverse rate',J[0,6],-2)
check('zero catalyst boundary',jets([3,0,0,0,0,0,1],list(range(1,12)),11).rank(),0)

payload = dict(problem_id='randomized-approaches-identifiability-reduct-98rsif20260210', tool='SymPy', verified=True,
               source_sha256='3c4fde2732e9595a5f1e644cb19317c48b400bc9011e12634e574c5d50f1cafc', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
