# When time averaging reverses the stability of a cancer treatment cycle

**Two counterexamples to the deterministic stability conjecture** · BioProblems Track B · 18 December 2026 · v1.0.0

A stable coexistence equilibrium of the time-averaged vector field can accompany an unstable cycle. The opposite mismatch also occurs. Both examples use the competitive two-population model with three positive phase durations.

## Target and scope

The [registered conjecture on adaptive therapy cycles](https://bioproblems.org/p/design-stability-cancer-adaptive-therapy-jmbs2025109504) comes from [Vilela, Fassoni and Neves, Mathematical Biosciences (2025)](https://doi.org/10.1016/j.mbs.2025.109504). See the [published abstract](https://pubmed.ncbi.nlm.nih.gov/40675323/), [author manuscript, §§3.1 and 3.3](https://arxiv.org/abs/2409.06867v1) and the explicit weighted average in [Vilela, Conjecture 1, pp. 62–63](https://www.mat.ufmg.br/posgrad/wp-content/uploads/TesesDissertacoes/Tese238.pdf#page=62).

The claim is universal over admissible cycles. A counterexample in the Lotka–Volterra family suffices for each implication. This leaves the separately restricted adjusted replicator model and stochastic fixation questions undecided. The parameter values here are constructed mathematical witnesses. They are independent of the illustrative tables in the paper and have no clinical interpretation.

## Two schedules

Write the phase field as

$$
F(x,y)=\big(r x(1-(x+a y)/k),\ s y(1-(b x+y)/l)\big).
$$

The columns use the physical rates and durations. Every terminating decimal is exact. Phases 1, 2 and 3 are the holiday, first drug and second drug. Repeat in this order.

| Case | Phase | r | s | k | l | a | b | T |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 1 | 3.1 | 2.6 | 7.2 | 4 | 0.4 | 0.3 | 1 |
| A | 2 | 0.1 | 1 | 1.2 | 4 | 0.4 | 0.3 | 1 |
| A | 3 | 0.3 | 0.4 | 0.9 | 1.5 | 2.6 | 3 | 1 |
| B | 1 | 1.1 | 2.6 | 8.9 | 8.9 | 1.1 | 2.2 | 1 |
| B | 2 | 0.4 | 0.8 | 2.5 | 8.9 | 1.1 | 1.8 | 1 |
| B | 3 | 0.02 | 0.05 | 2 | 0.8 | 1.3 | 0.2 | 20 |

Let $P$ be the composition of the three flows for the indicated durations. The certificate rescales each phase to one time unit by multiplying its rates by its duration. Define $R=10^{-14}$. The centers below specify closed squares of radius $R$ in the maximum norm.

| Case | Center x | Center y |
|---|---:|---:|
| A | 1.15605139090744616165290 | 0.54394690391445118991980 |
| B | 1.21406461848070348867963 | 0.93459274439542629153063 |

The entire squares satisfy the source conditions. In phase 2, $k_2<l_2/b_2$, $k_2/a_2<l_2$, $k_2<k_1$, $b_2\le b_1$, $l_2=l_1$ and $a_2=a_1$. Both $k_3$ and $l_3/b_3$ lie below $\min(k_1,l_1/b_1)$. Both $l_3$ and $k_3/a_3$ lie below $\min(l_1,k_1/a_1)$. For the initial state, write $F_1=(u,v)$ and $F_3=(w,z)$. The certificate checks $u,v>0$, $w,z<0$ and $vw-uz>0$, the strict cost-of-resistance inequality. Positive phase rescaling preserves this sign. Throughout each respective phase the signs are $(+,+)$, $(-,+)$ and $(-,-)$. In particular the periodic points below give nonconstant cycles in the interior.

## The average

The comparison system uses $\bar F=\sum T_i F_i/\sum T_i$. In the notation $\bar F(z)=\mathrm{diag}(z)(g-Cz)$, exact arithmetic gives the following values.

| Case | g | C in row order | Positive equilibrium q | Determinant of the linearization |
|---|---|---|---|---|
| A | (7/6, 4/3) | (61/216, 193/540), (107/300, 7/18) | (5550/4289, 9615/4289) | −23717/463212 |
| B | (19/220, 1/5) | (538/24475, 6363/244750), (1877/39160, 581/7832) | (3305549/1053014, 4922145/7371098) | 410816601/509658776000 |

Both traces are negative. The equilibrium in A is a saddle. In B there is global asymptotic stability in the strictly positive quadrant. To see the global claim, set $E(q,x)=x-q-q\log(x/q)$ and $V=5E(q_1,x)+2E(q_2,y)$. Write $u=x-q_1$ and $v=y-q_2$. Differentiating along solutions gives

$$
-\dot V=5u(C_{11}u+C_{12}v)+2v(C_{21}u+C_{22}v)
\ \ge\ (u^2+v^2)/200.
$$

The inequality follows by completing a positive multiple of $(9u+10v)^2$ and retaining two positive square terms. The logarithm bound $\log t\le t-1$ applied at $t=\sqrt{x/q}$ gives $E(q,x)\ge (\sqrt{x}-\sqrt{q})^2$. Hence sufficiently low sublevels stay in any prescribed neighborhood of the equilibrium. Every positive trajectory enters any such sublevel. Otherwise continuity of $V$ at the equilibrium keeps the trajectory at a positive distance and forces $V$ below zero in finite time. Smoothness gives local solutions. The per-capita growth rates are bounded above by the two components of $g$, precluding finite-time growth to infinity. On every finite interval the per-capita rates are then bounded below as well, so initially positive coordinates stay positive by the scalar exponential formula. Continuation gives global forward solutions. The same existence argument applies phase by phase.

## Validated flow and stability

Integrate the augmented system $Z'=(F(z),DF(z)U)$, where the initial matrix $U$ is the identity. Carry it across switches without resetting. Phase durations are fixed, so the final $U$ is $DP$. The code uses interval endpoints in multiples of $10^{-46}$ and integer floor and ceiling operations.

For each of 48 steps per rescaled phase take the initial box $W$ and construct a box $B$ with $W+[0,h]G(B)\subset\mathrm{int}(B)$, where $G$ denotes the augmented field and $h=1/48$. The integral equation rules out a first exit. Boundedness in the tube gives continuation through the step. For the expansion in normalized step time, compute coefficients recursively by

$$
C_0=W,\qquad C_{j+1}=\frac{h}{j+1}[t^j]G\left(\sum_{i=0}^{j} C_i t^i\right).
$$

Use the sum through degree 21 and add the order-22 coefficient evaluated with initial box $B$ as an interval remainder. The recurrence computes scaled derivatives divided by factorial. The autonomous equation allows evaluation at any state in the tube. Taylor's theorem therefore encloses each component even when remainder times differ. There is no Taylor expansion across a switch. All claims use outward bounds. The code also integrates the center separately to bound the residual.

Define $H(z)=z+L(P(z)-z)$. For A use the identity. For B use the invertible matrix with rows $(-8.925,5.723)$ and $(2.556,-0.438)$. The validated upper bounds are

| Case | Maximum norm of H(c) − c | Induced maximum norm of DH on the square | Larger multiplier of P |
|---|---:|---:|---:|
| A | ≤ 10⁻²² | ≤ 0.905329 | (0.777, 0.778) |
| B | ≤ 10⁻²¹ | ≤ 0.000497 | (1.096, 1.097) |

Both bounds on the residual are below $R/1000$. Both derivative bounds are below $49/50$. Apply the one-dimensional mean value theorem to each row along each segment in the square. The contraction theorem now gives a fixed point at distance at most $0.981R$ from the center. Invertibility of $L$ makes this an exact fixed point of $P$. In case A the return map itself contracts.

For B, the derivative of the actual return map has diagonal entries positive and off-diagonal entries negative. For its rows $(m,n)$ and $(o,p)$, the enclosures give $m-n/4>1.05$ and $p-4o>1.05$. Consequently, differences satisfying $\Delta x\ge t$ and $-\Delta y\ge t/4$ satisfy the same inequalities with $1.02t$ after a return, as long as both starting states lie in the square. Arbitrarily small perturbations of the periodic point in this cone must leave a fixed neighborhood. This proves instability. The multiplier intervals independently follow by signs of the characteristic polynomial at the listed endpoints and at 0 and 0.05.

For the averaged dynamics the certificate also bounds the derivative of the time-one map in A and the time-eight map in B in coordinates $(x,y/d)$ with $d=(C_{11}/C_{12}+C_{21}/C_{22})/2$. The first expands the analogous cone with equal coordinate weights. The second contracts. The calculation with raw parameter means is an additional sensitivity check. The conjecture uses the vector-field mean.

A fixed schedule gives joint continuity of the within-period solution in time and initial state, including at the switching times by composition. On a compact interval this gives uniform control between successive returns near the periodic point. Convergence and stability of the return iterates yield asymptotic stability of the cycle at matching phase. Escape at returns already establishes instability.

## Verification boundary

- [Lean statements](../lean/BioProblems/Statements/AdaptiveCycleReversal.lean) and [Lean proofs](../lean/BioProblems/Proofs/AdaptiveCycleReversal.lean) prove the exact mean fields, equilibrium arithmetic, the global convergence and stability theorem for positive forward solutions of B, and the return-map conclusions from the derivative and residual bounds.
- The [reproducible interval verifier](../certificates/design-stability-cancer-adaptive-therapy-jmbs2025109504/verify.py) and its [certificate](../certificates/design-stability-cancer-adaptive-therapy-jmbs2025109504/certificate.json) supply those bounds. They use SymPy for exact polynomial construction and a fixed-point interval implementation for the flow.
- The ordinary differential equation existence, differentiability, variational equation, Taylor enclosure argument and continuous-time transfer above are mathematical arguments outside Lean. The result is a computer-assisted disproof. Independent external review and priority have not been established.

To reproduce in a checkout with the project prerequisites, run the following commands at the repository root.

```sh
python3 certificates/design-stability-cancer-adaptive-therapy-jmbs2025109504/verify.py
python3 scripts/verify_lean.py
python3 scripts/verify_certificates.py
python3 scripts/validate_catalog.py
```
