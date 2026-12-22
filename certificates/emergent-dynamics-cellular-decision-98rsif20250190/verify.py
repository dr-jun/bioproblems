"""Exact checks. PMC12364581, theorem 2.1, steady-state prevalence and §4.5, (4.11) and T3–T6. https://pmc.ncbi.nlm.nih.gov/articles/PMC12364581/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

# Each bit is indexed by a subset of the inputs. Ones form a down-set.
def downsets(m):
    if m==0:
        return [0,1]
    prev = downsets(m-1)
    return [u | (v << (1 << (m-1))) for u in prev for v in prev if u & v == v]

def layers():
    ds = downsets(5)
    mask = (1 << len(ds)) - 1
    incl = [sum(1<<i for i,u in enumerate(ds) if (u>>t)&1) for t in range(32)]
    sub, sup = [], []
    for u in ds:
        lo = hi = mask
        for t,bits in enumerate(incl):
            if (u>>t)&1:
                hi &= bits
            else:
                lo &= mask ^ bits
        sub.append(lo)
        sup.append(hi)
    w7 = []
    chunks = [[i for i in range(8) if (j>>i)&1] for j in range(256)]
    for low in sub:
        # Split on the last two coordinates. Both middle slices lie in [z,u].
        w7.append(sum((low & sup[8*k+i]).bit_count()**2
                      for k,b in enumerate(low.to_bytes((low.bit_length()+7)//8, 'little')) if b
                      for i in chunks[b]))
    for m, weights in [(5,[1]*len(ds)),(6,[a.bit_count() for a in sub]),(7,w7)]:
        d = sum(weights)
        values = [sum(w for u,w in zip(ds,weights) if u >> ((1<<j)-1) & 1) for j in range(6)]
        values += [d-values[m-j] for j in range(6,m+1)]
        yield m+1,d,values

expected = [(n,len(ds),[sum((u>>((1<<j)-1))&1 for u in ds) for j in range(n)])
            for n in range(2,6) for ds in [downsets(n-1)]]
expected += [(6, 7581, [7580, 7413, 5573, 2008, 168, 1]), (7, 7828354, [7828353, 7820773, 7232705, 3914177, 595649, 7581, 1]), (8, 2414682040998, [2414682040997, 2414674212644, 2395633471976, 1849331398154, 565350642844, 19048569022, 7828354, 1])]
for n,d,values in list(layers()):
    nd,dd,vv = expected[n-2]
    check(f"D({n-1})",s.Integer(d)-dd)
    check(f"layers {n}",sum((i-j)**2 for i,j in zip(values,vv)))
for n,d,V in expected:
    U = [d-i for i in V]
    counts = [s.Integer(V[k-1] if k else 1)**k*s.Integer(U[k] if k<n else 1)**(n-k) for k in range(n+1)]
    check(f"T{n} complement",sum((i-j)**2 for i,j in zip(counts,reversed(counts))))
    check(f"T{n} central peak",sum(int(bool(counts[k]>=counts[k+1])) for k in range(n//2)))
    for k, val in enumerate(counts[:n//2+1]):
        check(f"T{n} fixed pattern k={k} count={val}",int(not 0<val<=d**n))
    if n==3:
        check("printed index would give 27",V[1]*U[1]**2-27)
        check("correct single high",counts[1]-45)
    if n==6:
        check("published six-node middle",counts[3]-5573**6)

payload = dict(problem_id="emergent-dynamics-cellular-decision-98rsif20250190", tool="SymPy", checks=checks,
               source_sha256="283765eee856150355d9ad69846d09596915cfe4225f8f1eb496332d2a9aa8fd", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
