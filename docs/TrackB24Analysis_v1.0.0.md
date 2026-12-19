# Track B · 24 · 원논문 수식과 해결 범위

공개 질문과 수학 명제의 원문은 각 JSON에 그대로 두었다. 아래의 해석적 논증은 별도로 작성했으며 Lean과 SymPy의 검증 범위는 항목별로 명시했다. 원논문의 수학적 주장을 독립적으로 재검토한 결과다. 임상 처방이나 저자가 남긴 미해결 추측의 최초 해결을 주장하지 않는다.

## 줄기세포가 두 운명 사이에서 균형을 이루는 조건 · `binary-cell-fate-decision-gene-nalpone0019358`

[A general model for binary cell fate decision gene circuits with degeneracy: indeterminacy and switch behavior in the absence of cooperativity](https://doi.org/10.1371/journal.pone.0019358) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC3098230.1/PMC3098230.1.xml) · [NIH iCite 인용 38회](https://icite.od.nih.gov/api/pubs?pmids=21625586)

Symmetric Eqs. (3.3)–(3.11), (3.14)–(3.15), Figures 2 and 4. PMC graphics e056–e065, e087, e089.

All nonnegative concentrations and symmetric kinetic coefficients on the nonsingular domain. Classify equilibria, existence and stability at and on either side of c=b and a=df, axes, endpoints, vanishing coefficients and attraction to the continuum. Distinguish deterministic degeneracy from noisy evidence.

협동 결합을 가정하지 않은 대칭 회로에서 어떤 조건으로 두 세포 운명 사이에 연속적인 평형이 생기는가?

자기 활성과 교차 억제가 같아지면 두 축을 잇는 평형 곡선이 생긴다. 식 (3.10)의 분모는 분해율 f가 아니라 d다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/FateContinuum.lean) 범위는 내부 평형의 필요충분조건, 농도비의 변화, 원점 미분과 오식 반례, 대칭 모드와 곡선 수직 방향의 부호이다.
- [수치·기호 검증 (SymPy)](../certificates/binary-cell-fate-decision-gene-nalpone0019358/verify.py) 범위는 두 축과 내부 평형의 야코비안, 임계 곡선 행렬식과 고유값이다.

Write D=xy+bx+cy+d, E=D(y,x). The symmetric field is x(a/D−f), y(a/E−f). Only points with both denominators positive belong to the system. First take a,b,d,f positive and c nonnegative. Let K=a/f−d. Axes and the diagonal are invariant by uniqueness. Each component above K/b when K>0 decreases. If K≤0 both decrease to zero, since any positive limit would have negative drift. At K=0 this is nonhyperbolic attraction. For K>0 the origin repels.

**Equilibria.** The two axial points have nonzero coordinate K/b. In the interior D=E=a/f forces (b−c)(x−y)=0. For b≠c the unique root s>0 on the diagonal solves s²+(b+c)s=K. Its Jacobian is −fs/(a/f) times the symmetric matrix with diagonal s+b and off-diagonal s+c. The two rates are −fs(2s+b+c)/(a/f) and fs(c−b)/(a/f), resolving the numerical stability statement analytically. At either axis equilibrium the radial eigenvalue is −f(a−df)/a, and the invading rate is f(b−c)(a−df)/(ac+(b−c)df). These give opposite stability exchanges. At equality b=c the segment of the curve (x+b)(y+b)=K+b² in the quadrant runs from one axis to the other. At every point including the endpoints the derivative has rank one and rates 0 and −f(2xy+b(x+y))/(a/f)<0. This is normal attraction, not asymptotic stability of any individual point.

**Selection from all starting ratios.** On positive trajectories the derivative of log(x/y) equals a(c−b)(x−y)/(DE). The sum cannot tend to zero or accumulate there, since both per-capita rates are uniformly positive near the origin. For x>y the ratio decreases toward 1 when b>c. A finite limit larger than 1 would keep x−y uniformly positive, contradicting the derivative formula on the compact trapping box. For c>b it instead tends to infinity by the same argument. Then y tends to zero. In both cases the limiting scalar drift on the limiting ray traps x at the unique positive root by the inward signs on either side. Exchange coordinates for x<y. At equality the ratio is exactly constant, so each ray selects its own intersection, including the axes. No conclusion about a stationary stochastic distribution is needed for the deterministic bifurcation in (3.14).

**Degenerate coefficients.** If f=0<a there is no nonzero equilibrium and at least one component of every nonzero solution diverges, since a bounded nonzero increasing pair would converge to a nonzero regular equilibrium. If a=f=0 every regular point is fixed. For a=0<f the field is pure decay. If d=0 the origin is excluded, as are axes when bc=0. At every other regular equilibrium the preceding positive-denominator formulas apply. With b=0,d>0 the axis flow is x′=fKx/d. If K<0 all trajectories decay; at K=0 both axes consist of equilibria and components never increase. When c>0 the larger component loses more slowly in relative terms, and the difference has derivative −fxy[(y+c)/D−(x+c)/E]. For x>y the logarithmic derivative of x−y is fxy(xy+d−c²)/(DE). This has finite absolute integral because −x′ bounds xy from below up to a positive factor on the initial box. Hence x−y has positive limit and the limit point lies on the x-axis. The diagonal decays to zero. For c=0 the ratio is constant and both positive components decay to zero. For K>0,b=0 the diagonal root still exists. With c=0 there is a normally attracting hyperbola xy=K on positive rays. With c>0 the diagonal is a saddle and off-diagonal positive solutions cannot stay bounded by the log-ratio argument and the nonzero axis drift. At d=0,b=0,c>0 a bounded pair cannot approach the origin since both rates are positive there, nor the open axis since the larger per-capita rate then diverges positively. Only stability relative to the regular domain is meant.

**Print audit.** Equation (3.10) divides a−df by f. Differentiating at zero divides it by d. Taking a=5,d=2,f=1 gives 3/2 instead of 3. This preserves the sign but changes the time scale. The correction is independent of the stability exchange.

## 약물 반응이 증가하다 감소하는 신호망의 조건 · `necessary-condition-non-monotonic-dose-240313862`

[A necessary condition for non-monotonic dose response, with an application to a kinetic proofreading model -- Extended version](https://arxiv.org/abs/2403.13862) · [원문](https://arxiv.org/src/2403.13862) · [OpenAlex 인용 3회](https://openalex.org/W4393111389)

J-graph definitions, syst_main, (A0), (A1), biphasic-stable, cor:summary, ex:biorxiv2.

Constant-sign C¹ Jacobian with negative diagonal, single scalar additive input of fixed nonzero derivative, connected regular steady branch. Both same and distinct output, arbitrary finite dimension. Test necessity of incoherent paths and prove the replacement signed-loop disjunction under A1, distinguishing A0.

안정된 평형에서 반응 방향이 바뀔 때 부호가 반대인 두 경로가 필수인가? 없다면 두 종류의 되먹임이 모두 필요한가?

원논문의 반증과 대체 정리를 재검증했다. 부호가 다른 두 경로 없이도 반응이 뒤집히며 안정 조건에서 이때 양·음의 되먹임이 모두 필요하다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/BiphasicLoop.lean) 범위는 매끄러운 반례의 평형, 미분과 기울기 상한, 이차함수 감소, 반대 부호 합의 항 및 귀환 부호이다.
- [수치·기호 검증 (SymPy)](../certificates/necessary-condition-non-monotonic-dose-240313862/verify.py) 범위는 야코비안과 두 반응 기울기, 양의 정부호 소행렬식, 출력 추가 후 이득이다.

The claim assessed is the conjunction in the catalog question, on the paper's **stable** branch. The historical IFFL conjecture itself is false. This is a re-verification with a smooth example and a direct resolvent proof. The unstable case has a different conclusion.

**Necessity in any finite dimension.** Write J for the Jacobian along a connected regular branch. Implicit differentiation gives gain g′(u)(−J)⁻¹[j,1]. The determinant of −J has fixed nonzero sign along the branch. Expand the indicated adjugate entry by permutations, or differentiate det(−J−t e₁ eⱼᵀ) at zero with a minus sign. The cycle containing the marked entry leaves a simple path 1→j, with its product of Jacobian entries. For j=1 use the empty path of product one. The remaining disjoint cycles each contribute minus their product because a cycle of length r has permutation sign (−1)^(r−1) and r matrix minus signs. Diagonal factors are positive. No path gives zero gain. If there are no opposite simple paths and no positive feedback cycle disjoint from any one path, all nonzero terms have the same fixed sign. Thus opposite gains require an IFFL or such a positive cycle. This part uses only regularity (A0), with the branch itself nonsingular.

**Why stability adds a negative cycle.** On a Hurwitz branch (A1) the inverse of −J equals the integral of exp(tJ) for t≥0. At each dose choose α large enough that J+αI has nonnegative diagonal. For each power in exp(t(J+αI)), the output entry sums products over walks. Remove diagonal steps and erase simple cycles. Without a negative feedback cycle reachable from 1 and leading to j, no removed cycle changes the sign. Without an IFFL all surviving paths agree, including the empty path for j=1. Multiplication by exp(−αt) and integration preserve that sign. Hence stable biphasic response without an IFFL requires BOTH loops in the stated locations. The argument also covers absent edges and repeated walks. The return path in the proof of stable-biphasic (1) should end at node 1, not 2. For example, the two walks 1→3→1 and 1→3→1→3→1 on a negative two-cycle have opposite signs, while a disconnected node 2 cannot close either walk. Inserting a cycle of sign −1 between a path and its return reverses the sign.

**Smooth witness under A1.** On real state space use

    x′=−x−y+u,    y′=x−y+z,    z′=−z+y+B(y),    w′=x−w
    B(y)=y²/(40(1+y²)).

The extra node w is optional. There is only one simple path from x to w. The x,y cycle is negative and the y,z cycle positive. The slope q=B′(y) lies in [−1/40,1/40] because 2|y|≤1+y². Thus all signs are fixed. At equilibrium u=y−B(y) is strictly increasing onto the real line, x=w=−B(y), z=y+B(y). The gain −q/(1−q) equals 1/81 and −1/79 at y=−1 and 1. For differences X,Y,Z from equilibrium let e be the difference of B values. The mean-value bound gives 1600e²≤Y². With the symmetric matrix P of rows (7,3,5),(3,8,7),(5,7,11), the quadratic V is at least the squared norm. Its derivative is −8 times that norm squared plus 2e(5X+7Y+11Z), at most −7 times the norm squared. Solutions are global by global Lipschitz continuity. This gives exponential convergence and, with e=qY, Hurwitz linearization. The last scalar filter also converges exponentially. Thus the counterexample needs neither an unstable branch nor a nonsmooth saturation.

**Boundary of the result.** Dropping stability, retain only positive edges outside the diagonal by replacing x′ with −x+y+u and keeping the rest. Now u=−y−B(y) and dx/du=q/(1+q) changes sign with no negative loop. The equilibrium is regular since 1+q>0. This explains why the stronger conclusion must retain the paper's stability qualification.

## 항암제 내성 전환과 장기 투여 최적화 · `optimal-dosing-anti-cancer-treatment-241216391`

[Optimal dosing of anti-cancer treatment under drug-induced plasticity](https://arxiv.org/abs/2412.16391) · [원문](https://arxiv.org/src/2412.16391) · [OpenAlex 인용 14회](https://openalex.org/W4413484444)

Models and methods, Supplement df0ftsuppl, avgratessuppl, (A), thm:linearcase and thm:uniformcase.

Positive bounded switching incl. positive minimum return, nonzero initial total, both pure endpoints, bounded measurable controls, linear and uniform induction I–III, finite terminal counts and infinite limsup, treatment transients, ties and limiting vs attained optima.

약물로 유도되는 내성 전환을 고려할 때 유한 기간 종료 시점의 세포 수와 장기 평균 성장률을 각각 어떻게 최소화하는가?

선형 유도는 일정한 농도, 균일 유도는 투여와 휴지의 비율로 장기 최솟값을 달성한다. 유한 기간 목적함수의 하한은 오차가 0으로 가는 별도 재귀식으로 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PlasticityControl.lean) 범위는 세포 수 보존식과 순증식률의 오기, 평형 특성식, 성장률 비교와 접선 부등식, 과도기 잔차이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-dosing-anti-cancer-treatment-241216391/verify.py) 범위는 행렬 고유값 간격과 분율, 접선 오차, 빠른 교대의 일차항이다.

Let a(c)=a₀−Kc/(1+c), b=λ₁, m=μ(c), n=ν(c), and 0≤c≤C. The supplement and the division/death process give a₀=b₀−d₀. In the main source the line after the type-1 rates repeats b₁−d₁ for type 0. For rates (3,1,2,1) that gives 1 instead of 2. The total balance fixes this without a choice of normalization. Use the paper's m,n bounded away from zero and K≥0. The zero-dose-only case C=0 is constant. Positive initial total stays positive by the total balance. Either pure initial type enters the interior immediately. For sensitive fraction x and log-total increment G,

    x′=F=(a−b)x(1−x)−mx+n(1−x),    G′=g=b+(a−b)x.

For fixed rates F has opposite signs at 0 and 1 and exactly one simple root y between. At r=g(y) the polynomial (r−a+m)(r−b+n)−mn vanishes with both factors positive. Thus r is the larger eigenvalue σ, increasing in a at fixed m,n. This also handles a=b, since the drift then becomes linear.

**An independent lower bound.** Record the time distribution of (x,a,m,n) up to T. Its support is contained in a compact product with the closed rate set (including the limiting positive-dose branch for uniform induction). Take a weakly convergent subsequence realizing the lower limit of average growth. For any continuous h(x), integrating h(x)F gives a bounded primitive increment divided by T. Thus the limit measure has conditional mean F equal to zero for almost every x. Formally the signed marginal with density F integrates to zero against all continuous tests, hence is zero. Conditional means of rates therefore give a constant-rate equilibrium at that x, with conditional mean cost exactly its σ. No endpoint can carry mass. For affine switching the conditional mean dose gives exactly the mean switching rates, and the tangent inequality for a gives a no larger proliferation rate. For uniform induction replace all on times by C, preserving m,n in mean and lowering a. When taking limits one can retain the on indicator as an extra compact coordinate, including on with limiting dose zero. Hence even the lower limit is at least

    min σ(a(c),b,m(c),n(c)) over [0,C]              (linear),
    min σ((1−p)Roff+p Ron) over p in [0,1]          (uniform),

where R is the full rate vector and Ron is evaluated at C. Minima exist by continuity. This proves both supplemental theorems, including conditions (A), without requiring (A) in the lower bound. Cases with just one changing transition, both, or no change are included. All minimizers can be found by evaluating both endpoints and interior zeros of ∂θ[(r−a+m)(r−b+n)−mn] at r=σ with r held fixed during differentiation. The root gap is strictly positive. If the analytic derivative vanishes identically every choice ties. Otherwise isolated zeros on the compact interval are finite since the formulas extend to a neighborhood. Retain every lowest value.

**Attainment.** A minimizing constant dose attracts all fractions to y. For uniform induction and any minimizing p take successive cycles of duration 1/k with fraction p at C and the rest off. There is no finite accumulation of switches. On cycle k, with h=1/k, the state increment is h times the averaged drift at its start plus O(h²) uniformly by bounded Lipschitz drift. Dividing minus the averaged drift by x−y extends to a continuous strictly positive function on [0,1] by simplicity. Thus the distance obeys dₖ₊₁≤(1−αh)dₖ+Bh² for large k and some α>0. For every ε>0 the positive part of dₖ−ε contracts by 1−αh eventually. Therefore x tends to y, also inside the cycles. The same expansion of the cost and divergent harmonic sum give the required average, including p=0,1. Each finite interval has finitely many monotone pieces, as required by (A). A fixed nonzero pulse period need not attain the bound. These are existence claims. A zero-density set of excursions can prevent convergence under other average-optimal policies.

**Transient and finite horizons.** For a decreasing path to a prescribed fraction, the excess growth per unit decrease is (g−σ*)/(−F) on F<0. A loop cannot have negative excess, by periodic repetition and the bound above. For linear induction the denominator after clearing 1+c is minus the polynomial Ac²+(A+B+D)c+D with A=−k x−m₁(1−x), B=−Kx(1−x), D=F(0,x), where k and m₁ are the two switching slopes in magnitude. The numerator is affine after clearing. Minimize by checking feasible endpoints, one-sided limits at excluded zeros and stationary points of the ratio (at most quadratic unless constant). Use the inequality directly if A=0. Under uniform induction, from the untreated equilibrium down to y*, off cannot decrease x. The derivative of (g−σ*)/F in a on the on branch has numerator x[(σ*−b+n_on)(1−x)−m_on x]. It is strictly negative for x>y* by the averaged root identity and n_on≤n_avg, m_on≥m_avg. Thus full on maximizes that ratio and minimizes excess per decrease. These change-of-coordinate results apply to monotone passages, not a fixed terminal-time constraint.

The supplement's replacement of the finite excess integral by the infinite one for sufficiently large T is not an identity. Take C=1, a₀=3, K=2, b=n=1, m=1+c. Full dose minimizes both F and g pointwise and g increases in x, so scalar comparison makes it optimal from the untreated equilibrium for every horizon. Its root is y=√2−1, below the untreated root. The gap obeys (x−y)′=−(2+x+y)(x−y) and g−σ*=x−y. Its tail is positive for every finite T, though exponentially small.

For the actual finite **infimum**, let A(c) be the two-type matrix. Use h=T/N. Start with V₀(v)=sum(v). Iterate Vⱼ₊₁(v)=min Vⱼ(exp(hA(c))v), over a uniform grid of mesh C/N including 0 and C for linear induction, and just {0,C} for uniform induction. Backtracking supplies admissible piecewise constant schedules. Here is an error certificate covering all transient paths. In each interval, replace the time-varying matrix by its mean. If all induced 1-norms are ≤M, the ordered integral expansion and the ordinary exponential agree through first order, so the difference has norm ≤(Mh)² exp(Mh). In the linear case the mean-dose matrix is entrywise no larger than the mean matrix. Their exponentials are ordered by adding a common scalar identity to make both nonnegative and using the series. Rounding dose to grid then costs at most h L(C/N) exp(Mh) by the integral difference formula with L a matrix Lipschitz bound. In the uniform case first replace any positive dose by C by the same cooperative comparison. The averaged off/on matrix can be implemented by a split cycle with another (Mh)² exp(Mh) error. Allow these split cycles with **any** duty p in the uniform recursion, or equivalently for the infimum use endpoint actions only: using a randomized constant endpoint with the same duty has the same first-order mean and the same error bound. Independent choices multiply in expectation. At least one deterministic sequence costs no more than that expectation. Telescoping the N intervals with positivity gives

    0 ≤ V_N(v) − inf n(T) ≤ ‖v‖₁ exp(MT) T [2M²h + L C/N],

taking L=0 for the binary case. Thus the limit determines the infimum exactly with constructive ε-optimal schedules. The criterion for a particular admissible path to attain it is equality of its terminal count to this limit, equivalently Bellman equality on each subinterval with the corresponding remaining-time value. Necessity follows by splicing a better tail, sufficiency by telescoping to time T. No assumption of a unique ordinary finite-time minimizer or exact finite-time equilibration is used.

## 병용약 농도 탐색에서 최적점을 놓치는 조건 · `concentration-optimization-combinatori-12859021043645`

[Concentration optimization of combinatorial drugs using Markov chain-based models](https://doi.org/10.1186/s12859-021-04364-5) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC8456646.1/PMC8456646.1.xml) · [NIH iCite 인용 7회](https://icite.od.nih.gov/api/pubs?pmids=34548014)

Methods Eqs. (1)–(3), Steps 1–5 and Additional file 1 Markov chain based algorithm, num_smpPer and interior branches.

Arbitrary finite m-level n-drug response tables under exact queries. Assess global argmax from adjacent preference and stationary mode, actual 9×9 sampling, ties and worst-case cost. Distinguish model guarantee from reported experiments.

이웃 농도의 반응을 비교해 얻은 정상분포의 최빈점은 항상 전체 조합에서 최적인가? 정확한 탐색에 필요한 최악의 평가 수는 얼마인가?

9×9 격자의 서로 다른 최고점이 같은 관측을 만든다. 모든 반응표를 허용하면 두 칸 이상에서 최악의 경우 전체 평가가 필요하다. 부록의 전이확률 갱신도 보정했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/CombinationGrid.lean) 범위는 미관측 최고점의 구별 불능, 세 상태 순위 역전, 잘못된 갱신과 보정, 상세균형 및 최빈점 일치, 식 (6)의 비유계성이다.
- [수치·기호 검증 (SymPy)](../certificates/concentration-optimization-combinatori-12859021043645/verify.py) 범위는 실제 간격의 누락 좌표, 반사 경계, 세 상태 정상분포와 음수 전이이다.

**Verdict.** The universal guarantee in the Methods and conclusion fails. This does not dispute the reported test successes. The domain is a finite grid of m levels for each of n drugs with an otherwise arbitrary exact score.

**Actual sampling.** The supplementary algorithm with num_smpPer=10 on 9×9 uses stride floor(9/√5)=4 in both directions. Consider two tables with the only one at (3,3) or (3,7), respectively, and zeros elsewhere, indexed from 1. Both already have minimum zero and maximum one. No sampled coordinate in {1,5,9}² or one-step neighbour hits either peak. Even the printed mixed sample indices for ε can only use rows or columns at the sampled levels. Every compared difference is zero, independently of random directions. The reflecting walk stays symmetric and stochastic when the stated additive updates are used, hence its unique stationary law is uniform by connectedness. All states tie, whereas the true maximum is unique. Even an implementation returning just one index on a tie has identical information on the two inputs. An implementation that reads all responses for normalization can of course directly maximize them, but cannot credit that to a sparse comparison rule.

**Strict reversal without sampling ties.** On a three-level line give the states scores (3,1,2), or their increasing normalization. Rows (17/20,3/20,0), (3/10,1/2,1/5), (0,1/20,19/20) favor uphill on each edge, with the middle preferring the larger peak. Detailed balance gives stationary mass (2,1,4)/7. The chain is irreducible and aperiodic. The unique mode is the last state. This tests the stated local premise independently of the particular update rule.

**Cost and repair.** With N=mⁿ>1, an exact algorithm for arbitrary tables needs N evaluations in the worst case. Return 1/2 on every queried entry. If any unqueried entry remains, assigning it 1 or 0 while setting all other entries to 1/2 gives incompatible correct answers (if no entries queried choose different singleton peaks). This also excludes a guaranteed smaller randomized budget: under a uniform hidden singleton peak the success probability with q probes is at most (q+1)/N, and the all-equal transcript argument on the finite family of single high/low deviations handles q=N−1 for sure success. Full enumeration with tied maxima retained suffices. For N=1 the answer is known with no probe. With measured scores a valid transition law uses positive strictly increasing weights w(f), symmetric proposal 1/(2n) on each grid edge, acceptance w_j/(w_i+w_j), and remaining mass on self. Every row sums to one and has positive diagonal. Edge flux with weights w_i is symmetric, so the unique limiting law is proportional to w and its entire argmax agrees. Constant responses tie everywhere without min-max scaling.

**Supplement audit.** In the top-edge left branch the commented-out decrement leaves a row sum 1+ε/12. In the third interior branch at centre (5,5), a decrement goes from index 40 to 43, not a neighbour. A positive difference of one makes that initial entry −1/12. The neighbouring sample index is also not a coordinate increment. A single correct uniform-row update computes ε using the actual paired endpoints, adds ε/4 toward the preferred endpoint, and subtracts ε/12 from each of the other three slots, reversing signs for the other row. This preserves mass and nonnegativity from a uniform start for |ε|≤1. Repeated updates need a feasible step cap or the balanced construction above. In Eq. (6) the displayed unbounded octant also permits f₆(0,0,z)=4z. Only a finite grid or a compact box can justify the benchmark's maximum by finiteness or continuity, respectively.

## 배아줄기세포에서 유전자 발현의 크기와 빈도 · `genome-wide-kinetic-properties-6sciadvaaz6699`

[Genome-wide kinetic properties of transcriptional bursting in mouse embryonic stem cells](https://doi.org/10.1126/sciadv.aaz6699) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC7299619.1/PMC7299619.1.xml) · [NIH iCite 인용 75회](https://icite.od.nih.gov/api/pubs?pmids=32596448)

Methods, intrinsic noise and b,f displays, turnover Eqs. (1)–(2), Nanog calibration.

Paired normalized alleles, positive means, degradation, Poisson boundary, inverse calibration and regulation of size and frequency. Keep causal question across mammalian cells.

포유류 줄기세포에서 유전자 발현이 한 번에 일어나는 양과 빈도는 어떻게 조절되는가?

전사량과 잡음에서 두 값을 역산할 수 있는 정확한 영역을 구했다. 기준 유전자가 하나일 때 보정계수가 구분되지 않는 예도 확인했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/AllelicBurst.lean) 범위는 유한 양수 해의 필요충분조건, 빈도 대소 비교, 표준화와 역산, 보정의 비유일성이다.
- [수치·기호 검증 (SymPy)](../certificates/genome-wide-kinetic-properties-6sciadvaaz6699/verify.py) 범위는 발현량과 빈도의 곱, 경계 민감도, 반감기 변환과 Nanog 반올림이다.

For paired allele counts X,Y with positive means u,v rescaled to a common positive mean t, h=E[(X/u−Y/v)²]/2 is the intrinsic squared noise. This uses the joint distribution, including covariance. A zero allele mean leaves this normalization undefined. With positive count mean μ and degradation γ, the displayed burst inversion has b=hμ−1 and bf=μγ. A unique positive finite pair exists exactly when hμ>1. Equality requires a limiting Poisson interpretation, not a finite frequency, and a negative burst size cannot be used. With γ=0 the positive-burst branch forces f=0; when also b=0 the product alone is uninformative. Between conditions the sign of the frequency change is the sign of μ₂γ₂b₁−μ₁γ₁b₂. At fixed μ,γ its sensitivity to h is −μ²γ/b², unbounded near the boundary.

Write r=N/E, i=I_g, j=I_s and z for the measured normalized ratio in Eq. (2). For positive i,j,z the unique nonnegative inverse exists iff iz≤1 and is (1−iz)/(izj). The old fraction is 1/(1+r); Eq. (1) gives half-life t log 2/log(1+r), infinite at r=0 in the limit, tending to zero for r→∞. A zero j erases r. A single reference leaves i=1/[z₀(1+jr₀)] undetermined as j varies. For example r₀=1,z₀=1 admits (i,j)=(1/2,1) or (2/3,1/2). With z=1/2 these give r=3 or 4. These are counterexamples to identification from one reference alone, not to the study's use of additional calibration data. Two distinct known r values identify the intercept i and slope ij of 1/z when both are positive. Nanog calibration is consistent within rounding. No causal identity of molecular regulators follows from this inversion.

여러 세포에서 전사 크기와 빈도를 독립적으로 바꾸는 인자의 인과 작용은 미확정이다.

## 줄기세포의 다능성이 유지되거나 사라지는 조건 · `modeling-signaling-dependent-pluripote-252msb20177952`

[Modeling signaling-dependent pluripotency with Boolean logic to predict cell fate transitions](https://doi.org/10.15252/msb.20177952) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC5787708.1/PMC5787708.1.xml) · [NIH iCite 인용 37회](https://icite.od.nih.gov/api/pubs?pmids=29378814)

Methods, Calculation of population properties based on strongly connected components, four displays.

All finite SCC counts, source columns, normalization, stationary and limiting laws, retention, inclusion thresholds, gene and lineage weights and causal maintenance or exit from pluripotency.

다능성 줄기세포의 상태가 유지되고 분화로 넘어가는 기전은 무엇인가?

출발 상태별로 정규화하려면 인쇄된 식의 합산 첨자를 바꿔야 한다. 내부 정상분포와 밖으로 나가지 않은 세포의 분포도 다를 수 있다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PluripotencyFlux.lean) 범위는 인쇄식 반례와 열 정규화 보정, 총확률 보존, 유지 확률이 1일 필요충분조건이다.
- [수치·기호 검증 (SymPy)](../certificates/modeling-signaling-dependent-pluripote-252msb20177952/verify.py) 범위는 11개 상태에서 보정 전후의 분포, 조건부 생존 분포, 주기적 반례이다.

The text indexes a column by the source j. Its displayed denominator sums across a target row. For counts [[2,1],[1,1]] this makes column sums 7/6 and 5/6. In general put d_j=Σ_i f_ij, M_ij=f_ij/d_j for positive d_j. Column sums are then one and M preserves probability. A zero column has no empirical internal conditional law. A singleton with a self transition has law one. For a finite strongly connected component (SCC) with a defined internal kernel, irreducibility gives a unique positive stationary vector v. Aperiodicity is needed for convergence from every profile: a deterministic two-cycle alternates. Cesàro averages always converge by the finite-state ergodic theorem.

This difference survives the size filter. In eleven states take ones everywhere with an extra one at (1,1). The printed matrix fixes the uniform column. The corrected law is proportional to column totals by symmetry, so the first profile has probability 12/122. If r_j is the one-step retention under the full chain, S=Σ v_j r_j is one exactly when all positively weighted profiles retain with certainty. A stationary law for the internally normalized kernel need not represent the population conditioned on survival. Starting at v the latter evolves after k steps as (M diag r)^k v normalized by its sum, whenever the sum is positive. Setting r₁=4/5 and the others to one separates these laws already at k=1.

Apply n>10 and S>0.7 strictly. For eligible components C, write e_C for the v-weighted ON fraction. The paper's expression score Σ n_C S_C e_C / Σ n_C lies between zero and Σ n_C S_C / Σ n_C. The component shares n_C S_C / Σ n_C S_C sum to one. These denominators differ, so the expression score is the share-weighted mean times mean retention. An empty eligible set gives no empirical average. Reported marker thresholds for Cdx2, EpiTFs, Gata6 and Oct4 are 0.7, 0.2, 0.5 and 0.3. Ties or competing markers require an explicit classification rule to assign one label. This algebra does not establish experimental fate transitions or determine whether the production code followed the text or the display.

신호 교란에 따른 실제 세포의 다능성 유지와 분화 전환을 결정하는 전체 조절망의 인과 검증이 남았다.
