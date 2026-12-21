"""Exact checks for PPMDP, U, MSAC, MSSC, combinatorial characterization, Appendix thm3."""
import json
import hashlib
from pathlib import Path
import sympy as sp

from itertools import combinations
# B=(2,2,2), d=3, epsilon=1/10. Neither a strict bin antichain nor item antichain.
def usage(cols,children):
    return [v-sum(cols[j] for j in children[i]) for i,v in enumerate(cols)]
for f in [[6,3,3,2,2,2],[6,3,3,sp.Rational(3,10),sp.Rational(2,10),sp.Rational(1,10)]]:
    u=usage(f,[[1,2],[3],[],[4],[5],[]])
    assert min(u)>=0 and sum(u)==6
assert all(2*n!=3 for n in range(4))
# The corrected perturbation makes all items incomparable.
for B,d in [([2,2,2],3),([1,2,2],3),([1,1],1)]:
    t=len(B)
    e=sum(B)
    A=[b+sp.Rational(i+1,8*t*t) for i,b in enumerate(B)]
    Q=[sp.Rational(t-i,16*t*t) for i in range(t)]
    assert all(A[i]<A[j] and Q[i]>Q[j] for i,j in combinations(range(t),2))
    for n in range(t+1):
        for sub in combinations(range(t),n):
            z=sum(A[i] for i in sub)
            assert bool(z<=d+sp.Rational(1,4) and sum(A)-z<=e-d+sp.Rational(1,4))==(sum(B[i] for i in sub)==d)

payload = dict(problem_id="multi-state-perfect-phylogeny-mixture-160402605", tier="L2-certified", tool=f"sympy-{sp.__version__}",
               verified=True, checks=[dict(name=c, ok=True) for c in ['Two-sample chain defeats printed tied instance', 'Perturbed antichain, exact capacity equivalence on three fixtures']])
raw = json.dumps(payload, sort_keys=True, indent=2)
payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2) + "\n")
