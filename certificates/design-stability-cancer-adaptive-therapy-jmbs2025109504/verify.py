"""Exact enclosures for two three-phase Lotka–Volterra return maps.

Source: Vilela, Fassoni and Neves, Math Biosci 2025, PMID 40675323.
arXiv:2409.06867, Lotka-Volterra Model & Cycle stability. Each tuple is
(10*T*r1, 10*T*r2, 10*k1, 10*k2, 10*a12, 10*a21, T).
Rescale each phase to [0,1]. No numerical ODE package or floating point.
The centers are guesses; neither closure nor stability is assumed.

A step starts with an interval W. Prove W+[0,h]F(B) lies strictly inside
B. By first exit and local existence for polynomial F, every solution from
W exists and remains in B through h. This includes the four variational
entries. Taylor coefficients are Lie derivatives / factorial, evaluated
by the polynomial convolution recurrence. Taylor's theorem applied separately
to each component bounds the last coefficient at an intermediate point in B.
All arithmetic rounds outwards, including the final printed enclosures.

For a return map P and center c, G(z)=z+L(P(z)-z). On the closed square
the induced infinity norm bound on DG and the bound on G(c)-c give a
self-map and strict contraction. Nonsingular L implies a true P-fixed point.
For the expanding case, in coordinates (dx,-dy), the derivative maps every
vector >= (t,t/4) to one >= 1.05*(t,t/4), by entrywise comparison. The
segment integral gives the same for differences in the square. See the Lean
proofs for contraction, escape and the algebraic stability tests.
"""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
import sympy as sp

PID = "design-stability-cancer-adaptive-therapy-jmbs2025109504"
S = 10**46
STEPS, ORDER = 48, 22
RADIUS = Q(1, 10**14)
CASES = {
    "A": ([(31,26,72,40,4,3,1), (1,10,12,40,4,3,1), (3,4,9,15,26,30,1)],
          ["1.15605139090744616165290", "0.54394690391445118991980"],
          [1, 0, 0, 1]),
    "B": ([(11,26,89,89,11,22,1), (4,8,25,89,11,18,1), (4,10,20,8,13,2,20)],
          ["1.21406461848070348867963", "0.93459274439542629153063"],
          ["-8.925", "5.723", "2.556", "-0.438"])
}
checks = []


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def check(ok, name):
    require(ok, name)
    checks.append(name)


class I:
    """[lo/S,hi/S], integer endpoints with a fixed common scale."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        if lo > hi:
            raise ArithmeticError("reversed interval")
        self.lo, self.hi = lo, hi

    @staticmethod
    def of(q):
        q = Q(q)
        n, d = q.numerator * S, q.denominator
        return I(n//d, -((-n)//d))

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, z):
        return I(self.lo+z.lo, self.hi+z.hi)

    def __sub__(self, z):
        return I(self.lo-z.hi, self.hi-z.lo)

    def __mul__(self, z):
        t = (self.lo*z.lo, self.lo*z.hi, self.hi*z.lo, self.hi*z.hi)
        return I(min(t)//S, -((-max(t))//S))

    def div(self, n):
        require(isinstance(n, int) and n > 0, "positive divisor")
        return I(self.lo//n, -((-self.hi)//n))

    def absmax(self):
        return max(-self.lo, self.hi)

    def show(self, places=10):
        d = 10**places
        def fmt(i):
            return ("-" if i < 0 else "") + str(abs(i)//d) + "." + str(abs(i)%d).zfill(places)
        return [fmt(self.lo*d//S), fmt(-((-self.hi*d)//S))]


ZERO, ONE, UNIT = I.of(0), I.of(1), I(0, S)
x, y, u, v, w, z = VAR = sp.symbols("x y u v w z")
U = sp.Matrix([[u, v], [w, z]])


def field(row):
    r, s, k, l, a, b, _ = row
    return sp.Matrix([r*x*(1-(x+a*y)/k), s*y*(1-(b*x+y)/l)])


def compile_field(row, dim):
    F = field(row)
    if dim == 6:
        J = F.jacobian([x, y])
        F = sp.Matrix([*F, *(J*U)])
    rules = []
    for expr in F:
        terms = []
        for powers, coefficient in sp.Poly(expr, *VAR[:dim], domain=sp.QQ).terms():
            indices = [i for i, n in enumerate(powers) for _ in range(n)]
            require(len(indices) in (1, 2), "linear or quadratic")
            terms.append((I.of(coefficient), *indices))
        rules.append(terms)
    return rules


def coeffs(W, rules, order):
    # Coefficients in the local variable tau=(time-time_i)*STEPS.
    C = [W]
    for n in range(order):
        nxt = []
        cache = {}
        for terms in rules:
            val = ZERO
            for term in terms:
                if len(term) == 2:
                    a, i = term
                    val = val + a*C[n][i]
                else:
                    a, i, j = term
                    if (i,j) not in cache:
                        cache[i,j] = sum((C[k][i]*C[n-k][j] for k in range(n+1)), ZERO)
                    val = val + a*cache[i,j]
            nxt.append(val.div((n+1)*STEPS))
        C.append(nxt)
    return C


def step(W, rules):
    box = W
    for _ in range(14):
        slope = coeffs(box, rules, 1)[1]
        image = [a+UNIT*b for a,b in zip(W, slope)]
        if all(B.lo < V.lo and V.hi < B.hi for B,V in zip(box, image)):
            break
        inflated = []
        for a,b in zip(W, image):
            gap = max(a.lo-b.lo, b.hi-a.hi)//4 + 10**12
            inflated.append(I(b.lo-gap, b.hi+gap))
        box = inflated
    else:
        raise ArithmeticError("no tube")
    poly = coeffs(W, rules, ORDER-1)
    rem = coeffs(box, rules, ORDER)[-1]
    return [sum(col, err) for col,err in zip(zip(*poly), rem)], box


def propagate(rows, W, key):
    endpoints, minima = [], []
    for i, row in enumerate(rows):
        rules = compile_field(row, len(W))
        r,s,k,l,a,b,_ = map(I.of, row)
        signs = [(1,1), (-1,1), (-1,-1)][i]
        margin = S*100
        for _ in range(STEPS):
            W, tube = step(W, rules)
            X, Y = tube[:2]
            margin = min(margin, X.lo, Y.lo)
            for val,sign in zip([k-X-a*Y, l-Y-b*X], signs):
                margin = min(margin, val.lo if sign == 1 else -val.hi)
        check(margin>0, f"{key} phase {i+1}: strict tubes, positivity and both flow signs")
        minima.append(str(Q(margin*10**6//S, 10**6)))
        endpoints.append([v.show() for v in W[:2]])
    return W, endpoints, minima


def averaged(rows, raw):
    total = sum(p[6] for p in rows)
    if raw:
        # Additional robustness test: average the raw r,s,k,l,a,b separately.
        params = [sum(p[j]*(1 if j<2 else p[6]) for p in rows)/total for j in range(6)]
        F = field(params+[1])
    else:
        # Main test: ∫ F(t,·) dt / period, with T already included in r,s.
        F = sum(map(field, rows), sp.zeros(2, 1))/total
    per = sp.Matrix([sp.cancel(F[0]/x), sp.cancel(F[1]/y)])
    B = -per.jacobian([x,y])
    q = B.inv()*per.subs({x:0,y:0})
    J = F.jacobian([x,y]).subs({x:q[0],y:q[1]})
    require(F.subs({x:q[0],y:q[1]})==sp.zeros(2,1), "equilibrium")
    return q, J, B


def mean_map(key, q, B, use_raw):
    # Work in (x,y/d) to make a single square norm / competitive cone suffice.
    # In these coordinates each row is again logistic. Sample the autonomous
    # system after a fixed positive time. Equilibrium is known exactly.
    d = (B[0,0]/B[0,1] + B[1,0]/B[1,1])/2
    time = 1 if key=="A" else (4 if use_raw else 8)
    growth = B*q
    row = [time*growth[0], time*growth[1], growth[0]/B[0,0],
           growth[1]/(B[1,1]*d), d*B[0,1]/B[0,0], B[1,0]/(d*B[1,1]), 1]
    expected = sp.diag(1,1/d)*sp.diag(x,d*y)*(growth-B*sp.Matrix([x,d*y]))*time
    require(d>0 and (field(row)-expected).applyfunc(sp.cancel)==sp.zeros(2,1), "change of coordinates")
    rad = I.of(RADIUS).lo
    require(rad==RADIUS*S, "exact radius")
    W = [I.of(t)+I(-rad,rad) for t in (q[0],q[1]/d)] + [ONE,ZERO,ZERO,ONE]
    rules = compile_field(row,6)
    for _ in range(STEPS):
        W,tube = step(W,rules)
        require(min(tube[0].lo,tube[1].lo)>0, "positive averaged flow")
    a,b,c,e = W[2:]
    tag = key+(" parameter" if use_raw else " field")+" mean map"
    if key=="A":
        check(min(a.lo,e.lo)>0 and max(b.hi,c.hi)<0 and min((a-b).lo,(e-c).lo)*50>51*S,
              tag+" competitive expansion >= 51/50")
    else:
        check(max(a.absmax()+b.absmax(),c.absmax()+e.absmax())*50<49*S,
              tag+" contraction <= 49/50")
    return dict(y_scale=str(d),time=time,derivative=[v.show() for v in W[2:]])


def verify(key):
    raw, center, prec = CASES[key]
    rows = [[sp.Rational(v,10) for v in p[:6]]+[sp.Integer(p[6])] for p in raw]
    a,b,c = rows
    check(all(t>0 for p in rows for t in p), key+" all rates, capacities, interactions and durations positive")
    check(b[2]<b[3]/b[5] and b[2]/b[4]<b[3] and b[2]<a[2] and b[5]<=a[5]
          and b[3]==a[3] and b[4]==a[4], key+" phase 2 constraints")
    h, k = min(a[2],a[3]/a[5]), min(a[3],a[2]/a[4])
    check(c[2]<h and c[2]/c[4]<k and c[3]<k and c[3]/c[5]<h, key+" phase 3 constraints")
    physical = [[row[0]/row[6],row[1]/row[6],*row[2:]] for row in rows]
    check(all((field(row)-field(real)*real[6]).applyfunc(sp.cancel)==sp.zeros(2,1)
              for row,real in zip(rows,physical)), key+" physical time change")
    for R in rows:
        r,s,k,l,j,h,_ = R
        direct = sp.Matrix([[r*(1-(2*x+j*y)/k),-r*j*x/k],
                            [-s*h*y/l,s*(1-(h*x+2*y)/l)]])
        require((field(R).jacobian([x,y])-direct).applyfunc(sp.cancel)==sp.zeros(2,2),
                "phase Jacobian")
    avg = {}
    for use_raw, what in [(False,"field"),(True,"parameters")]:
        q, J, B = averaged(rows, use_raw)
        check(min(q)>0 and min(B)>0 and J.trace()<0 and J.det()==q[0]*q[1]*B.det()
              and (J.det()<0 if key=="A" else J.det()>0), key+" "+what+" mean: positive equilibrium and hyperbolicity")
        avg[what] = dict(equilibrium=list(map(str,q)), trace=str(J.trace()), determinant=str(J.det()),
                         competition=list(map(str,B)), flow=mean_map(key,q,B,use_raw))
    ctr = list(map(I.of,center))
    rad = I.of(RADIUS).lo
    require(rad==RADIUS*S and all(p.lo==p.hi for p in ctr), "exact center and radius")
    W = [p+I(-rad,rad) for p in ctr]
    X,Y = W
    def rates(row):
        r,s,k,l,p,q,_ = map(I.of, row)
        return r*X*(k-X-p*Y)*I.of(1/row[2]), s*Y*(l-Y-q*X)*I.of(1/row[3])
    dx,dy = rates(a)
    ex,ey = rates(c)
    gap = dy*ex-dx*ey
    check(dx.lo>0 and dy.lo>0 and ex.hi<0 and ey.hi<0 and gap.lo>0,
          key+" initial region and strict cost of resistance")
    P, _, _ = propagate(rows,ctr,key+" center")
    result, ends, minima = propagate(rows,W+[ONE,ZERO,ZERO,ONE],key+" square")
    m,n,o,p = result[2:]
    l1,l2,l3,l4 = map(I.of,prec)
    det = l1*l4-l2*l3
    check(det.lo>0 or det.hi<0, key+" invertible preconditioner")
    a0,b0 = [v-w for v,w in zip(P,ctr)]
    residual = max((l1*a0+l2*b0).absmax(),(l3*a0+l4*b0).absmax())
    D = [ONE+l1*(m-ONE)+l2*o, l1*n+l2*(p-ONE),
         l3*(m-ONE)+l4*o, ONE+l3*n+l4*(p-ONE)]
    norm = max(D[0].absmax()+D[1].absmax(), D[2].absmax()+D[3].absmax())
    check(residual*1000<rad and norm*100<94*S, key+" strict contraction and self-map")
    check(m.lo>0 and p.lo>0 and n.hi<0 and o.hi<0, key+" competitive signs")
    if key=="A":
        check(norm*100<92*S and prec==[1,0,0,1], "A return itself contracts")
    else:
        check((m-n.div(4)).lo*20>21*S and (p-o*I.of(4)).lo*20>21*S,
              "B cone expansion factor at least 21/20")
    def char(t):
        v = I.of(Q(t))
        return (v-m)*(v-p)-n*o
    lo,hi = ("0.777","0.778") if key=="A" else ("1.096","1.097")
    check(char("0").lo>0 and char("0.05").hi<0 and char(lo).hi<0 and char(hi).lo>0,
          key+" characteristic signs isolate both multipliers")
    return dict(columns=["r1","r2","k1","k2","a12","a21","duration"],
                physical=[[str(t) for t in row] for row in physical],center=center,preconditioner=prec,
                averaged=avg,cost_gap_scaled=gap.show(),phase_endpoints=ends,positive_margins=minima,
                derivative=[v.show() for v in result[2:]],preconditioned_derivative=[v.show() for v in D],
                residual_bound=I(0,residual).show(22)[1],norm_bound=I(0,norm).show()[1],
                multipliers=[["0","0.05"],[lo,hi]])


def main():
    results = {key:verify(key) for key in CASES}
    payload = dict(problem_id=PID,tool="SymPy + outward-rounded integer intervals", verified=True,
                   radius=str(RADIUS),steps_per_phase=STEPS,taylor_remainder_order=ORDER,scale=str(S),
                   cases=results,checks=checks)
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2,ensure_ascii=False)+"\n")
    print(payload["sha256"])


if __name__ == "__main__":
    main()
