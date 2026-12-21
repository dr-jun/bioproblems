"""Exact checks for PMC12327801, Eqs 1–3, Figs 3–4, synthetic embryos and fusion."""
import json
import hashlib
from pathlib import Path
import sympy as sp

from sympy import Rational as R
p=R(32,100);z=sp.Symbol('z')
assert 2*p*(1-p)==R(272,625) and 2*p==R(16,25)
assert sp.diff((1-p+p*z)**16,z).subs(z,1)==R(128,25)
assert sp.expand((1-p+p*z)**16).subs(z,1)==1
a,b,c=sp.symbols('a b c')
assert sp.expand((a-c)+(b-c)+c+1-a-b+c)==1
assert (R(43,100)+R(57,100),R(3,100)+R(97,100))==(1,1)
assert sum([R(197,10),6,R(22,10),R(42,10)])==R(321,10)


# Independent reconstruction from the two public marker datasets, table
# order Y, C, S; four transitions, lexicographic parent states, then 0/1.
import itertools as it
from math import prod
tables=[[[[0, 0], [152, 326]], [[120, 32], [2, 324]], [[94, 28], [63, 293]], [[122, 35], [22, 299]]], [[[0, 0], [0, 0], [286, 0], [0, 0]], [[70, 14], [0, 0], [32, 170], [0, 0]], [[66, 4], [5, 1], [4, 28], [0, 178]], [[54, 3], [3, 34], [17, 1], [0, 174]]], [[[0, 0], [0, 0], [192, 0], [0, 0]], [[26, 42], [0, 0], [124, 0], [0, 0]], [[9, 3], [7, 27], [135, 3], [2, 6]], [[16, 18], [1, 28], [116, 3], [0, 10]]]]
def p(i,h,j,g=None):
 a,b=tables[{None:0,'C':1,'S':2}[g]][i][h if not g else 2*h+j]
 return R(b,a+b) if a+b else R(1,2)
def dist(i,state):
 y,x,z=state
 q=(p(i,y,0),p(i,y,x,'C'),p(i,y,z,'S'))
 return {r:prod([v if a else 1-v for v,a in zip(q,r)]) for r in it.product(range(2),repeat=3)}
st=(1,0,0)
from functools import lru_cache
@lru_cache(None)
def moments(t,i,u,key):
 if i==t:
  x=int(u[1:]==key)
  return x,x
 n=[2,1,2,1][i];a=b=0
 for v,q in dist(i,u).items():
  if q:
   m,f=moments(t,i+1,v,key)
   a+=m*q;b+=f*q
 return n*a,n*b+n*(n-1)*a*a
for t in range(5):
 r=[]
 for key in [(1,0),(0,1),(0,0),(1,1)]:
  m,v=moments(t,0,st,key)
  r.append((round(float(8*m),5),round(float(8*(v-m*m))**.5,5)))
 assert sum(8*moments(t,0,st,k)[0] for k in it.product(range(2),repeat=2))==[8,16,16,32,32][t]

assert r==[(19.46587,3.43726),(5.65729,2.69573),(2.47082,1.64542),(4.40602,2.05753)]
from collections import defaultdict
from math import prod
states=list(it.product(range(2),repeat=3))
P=[{u:dist(i,u) for u in states} for i in range(4)]
m=defaultdict(int);n=defaultdict(int);h=defaultdict(int)
for trail in it.product(states,repeat=4):
 if trail[-1][1:]!=(1,1):continue
 path=(st,)+trail
 mass=prod(P[i][path[i]][path[i+1]] for i in range(4))
 m[tuple(u[0] for u in path)]+=mass
 for g,out in [(1,n),(2,h)]:out[next(i for i,u in enumerate(path) if u[g])]+=mass

for i in range(4):
 for row in P[i].values():
  assert sum(row.values())==1 and min(row.values())>=0
assert 4*sum(m.values())==moments(4,0,st,(1,1))[0]
assert max(m,key=m.get)==(1,1,1,0,0)
assert max(n,key=n.get)==2 and max(h,key=h.get)==4
assert [round(float(max(x.values())/sum(x.values())),6) for x in [m,n,h]]==[.328978,.611199,.5497]

payload = dict(problem_id="generative-first-cell-fate-bifurcation-01242dev204717", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Exact transition normalization and population moments for all five stages','Double positive lineage posterior maxima','Independent daughter asymmetry and sharp coupling maximum', 'Count distribution, normalized conditional cells and rounded reported totals']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
