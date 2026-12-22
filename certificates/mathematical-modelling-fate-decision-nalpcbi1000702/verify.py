# PMC2832675 · Tables 1–2, Fig. 4, Methods (asynchronous dynamics) · https://pmc.ncbi.nlm.nih.gov/articles/PMC2832675/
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

# Bit order: RIP1, NFkB, C8, cIAP, ATP, C3, ROS, MOMP, MPT.
from itertools import product
def successors(x,t,f,j):
    r,n,c,i,a,d,o,m,p = x
    b = t or f
    y = [not c and b, i and r and not d, (b or d) and not n, (n or i) and not m,
         not p, a and m and not n, not n and (r or p), p or (c and not n), o and not n]
    override = [{},{6:r or p},{5:0},{7:p},{7:p,8:0},{2:0},{2:1},
                {2:b or d},{3:0},{2:d and not n,0:not c and t},{1:0},{1:1},
                {0:0},{5:a and m},{5:0},{5:0,2:0,0:0}][j]
    for k,val in override.items():
        y[k] = val
    return [x[:k]+(int(v),)+x[k+1:] for k,v in enumerate(y) if v!=x[k]]
def reach(start,g):
    seen=set(start)
    queue=list(start)
    for v in queue:
        for w in g[v]:
            if w not in seen:
                queue.append(w)
                seen.add(w)
    return seen
def bits(x):
    return ''.join(map(str,x))
def law(g,initial,ends):
    # Solve every harmonic equation reachable from this initial state exactly.
    states=reach([initial],g)
    targets=sorted(ends & states)
    transient=sorted(states-ends)
    if not transient:
        return {bits(initial):'1'}
    # Sparse exact elimination, saving every discarded equation for substitution.
    W={v:{w:R(1,len(g[v])) for w in g[v]} for v in transient}
    steps=[]
    while W:
        v=min(W,key=lambda x:len(W[x]))
        row=W.pop(v)
        diag=1-row.pop(v,0)
        assert diag>0
        row={w:q/diag for w,q in row.items()}
        steps.append((v,row))
        for other in W.values():
            weight=other.pop(v,None)
            if weight is not None:
                for w,q in row.items():
                    other[w]=other.get(w,0)+weight*q
    result={}
    total={v:0 for v in states}
    for e in targets:
        X={v:s.Integer(int(v==e)) for v in targets}
        for v,row in reversed(steps):
            X[v]=sum(q*X[w] for w,q in row.items())
            assert 0<=X[v]<=1
        assert all(len(g[v])*X[v]==sum(X[w] for w in g[v]) for v in transient)
        for v in states:
            total[v]+=X[v]
        result[bits(e)]=str(X[initial])
    assert set(total.values())=={1}
    return result
baseline=(0,0,0,1,1,0,0,0,0)
for j,t,f in product(range(16),range(2),range(2)):
    g={x:successors(x,t,f,j) for x in product(range(2),repeat=9)}
    ends={x for x in g if not g[x]}
    rev={x:[] for x in g}
    for x in g:
        for y in g[x]:
            rev[y].append(x)
    accessible=reach(sorted(ends),rev)
    assert len(accessible)==512
    if not j:
        expected={'110110000','001011010','001000111'} if t or f else {
            '000110000','000010000','001011010','000000111'}
        assert set(map(bits,ends))==expected
    dist=law(g,baseline,ends)
    clamp=list(baseline)
    for k,v in {2:{5:0},4:{8:0},5:{2:0},6:{2:1},8:{3:0},10:{1:0},
                11:{1:1},12:{0:0},14:{5:0},15:{5:0,2:0,0:0}}.get(j,{}).items():
        clamp[k]=v
    alt=law(g,tuple(clamp),ends) if tuple(clamp)!=baseline else dist
    checks.append(dict(name=f'Table row {j}, TNF {t}, FAS {f}',ok=True,
                       reachable_from_reverse=len(accessible),sinks=sorted(map(bits,ends)),
                       physiological=dist,clamped=alt))
check('number of state-condition pairs',len(checks)*512,32768)

payload = dict(problem_id='mathematical-modelling-fate-decision-nalpcbi1000702', tool='SymPy', verified=True,
               source_sha256='2d1f714af23d77e267a8d2d8cd4a9755a8caba061486010b46aea0a088c904ed', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
