# Track B 46 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 항암 주사 예약과 간호사 초과근무 · stochastic-programming-approach-chemotherapy-a-200106806

**완전 증명**  [원문](https://arxiv.org/abs/2001.06806) · Two-stage SMIP, timeeq to Isign, Proposition 1 and Appendix

**등록 범위** All three costs, ordered starts, identical resources, scenarios, integer appointments, overtime cap. Resolve fixed-sequence recourse claim and give complete finite scheduling formulation.

등록된 2단계 예약 문제를 유한 최소화로 풀었다. 원고 명제 1의 즉시 배정은 비용 9.7로, 1분 기다리는 배정의 5.9보다 비싸다.

Take one scenario, H=L=10, two identical chairs and two identical nurses. Fix appointments 0,1 in this order, preparation 2,2 and infusion 14,13, weights (1,8,1)/10 as in the numerical study. The first nurse is occupied with preparation at minute 1, so first availability forces two nurses whatever the initial tie. Completions 16,16 give waiting 0, nurse overtime 6+6, chair idle 0+1. Instead assign both to one nurse, on separate chairs, at 0,2. Completions 16,17 give waiting 1, overtime max(6,7)+0, idle 0+2. The first infusion may overlap the second preparation. Both meet the cap, order and all active precedence inequalities (take M=100). The cost difference is 5λ₂−λ₁−λ₃. Relabelling future nurse work can change the sum of nurse maxima. The counterexample survives duplicating the scenario or a sufficiently small perturbation of durations.

For a fixed order, appointments and assignments, compute starts u by the displayed maximum in the record, ignoring empty predecessor sets. Induction proves feasibility and componentwise minimality among schedules with these assignments. A missed cap is therefore infeasible. Choose each overtime as max(0, last completion minus H), where last means the largest discharge among that nurse's patients. Choose each chair closing time as max(H, largest discharge), subtract assigned total service for idle. These are nonnegative by nonoverlap and minimize all nonnegatively weighted terms simultaneously for these assignments. Thus take the least feasible cost over all assignments separately in each scenario, average with scenario probabilities, then minimize over appointments and orders. Retain all ties or return infeasibility. For finite scenarios and integer appointments this is finite: appointments in a shift are bounded, and in any feasible schedule every discharge is at most H+L. Unused resources contribute zero overtime or H idle. An empty list is immediate. If interpreting the displayed inequalities literally with unbounded-below integer appointments or cyclic tied orders, fix all finitely many binary choices and solve each remaining rational mixed-integer linear program, enforcing the stated shift bounds for the operational interpretation. Cycles of weak precedence force coincident starts, so an arbitrary tie order preserving the strict times works for zero-duration ties. This is an exact characterization, with no runtime or hospital-outcome claim.

**오식·해석 감사** arXiv 명제 1은 반례로 기각했다. 등록 질문 전체에는 대체 최적화 해법을 제공했다. 학술지 판본의 오류 여부는 판정하지 않았다.

**형식증명 (Lean 4)** 두 시작 시각의 가능 조건과 비용 차이, 선행 제약을 따른 최소 시작 시각의 귀납적 최적성.

**수치·기호 검증 (SymPy)** 간호사·의자 배정 16가지의 비용 최솟값과 탐욕 배정의 비용을 유리수로 대조.

## 만성 골수성 백혈병의 월별 치료 순서 · optimized-treatment-schedules-chronic-myeloid-160404913

**완전 증명**  [원문](https://arxiv.org/abs/1604.04913) · Hierarchical ODE, OTP, toxicity modeling, Appendix toxlin and odelin

**등록 범위** Exact finite horizon with all four layers, all malignant types, three drugs or rest, initial and all subsequent ANC limits incl equality, preexisting mutants, ties, infeasibility.

모든 유한 월수에 대해 원래의 세포 동역학과 호중구 하한을 유지하는 최적 순서의 재귀식을 유도했다.

Use the stated objective of all malignant types and layers. The displayed OTP objective repeats type 2 across i. Two malignant types with counts 1 and 2 at each of four layers give 8 instead of 12. If that literal objective is wanted, replace just V₀ by its literal sum. The printed toxlin credits b even on a drug. Starting at 3000, four decrements of 350 and one of 300 reach 1300 legally. A further 350 gives 950, while the printed cap gives 2950. The corrected expression in the record follows by checking the four one-hot cases.

For nonnegative initial counts, rates and crowding coefficients, the stem vector field with denominators 1+pᵢΣx₁ᵣ is locally Lipschitz on a neighbourhood of the orthant. Each stem stays nonnegative by its scalar exponential representation, bounded by its unconstrained birth exponential over any finite interval. For each lower layer the exact solution is its decayed initial count plus the integral from 0 to t of bₗᵢ xₗ₋₁,ᵢ(u) exp(−dₗᵢ(t−u)) du. These facts give global continuation, including zero and equal rates. Denote the full monthly flow by Φⱼ. If the stem rates are independent of j, the lower-layer map is exactly affine with linear part exp(Aⱼ Δt) and forcing given by the stem convolution. Otherwise use the full flow.

At any node with y below L assign +∞. Otherwise at zero remaining months take V₀. For m>0 discard actions giving y′<L and take the minimum in the record over the remaining actions including rest, with empty minimum +∞. Any feasible word has such a first action, and its suffix costs at least the child value by induction. Conversely concatenating any minimizing action and minimizing feasible suffix attains this value. Induction recovers every optimal schedule including ties, for each specified initial mixture. A rest-only plan is feasible for L≤y≤U and b≥0. The result is an exact solution by finite nested minima of flows, not a guarantee of efficient numerical comparison of near-ties. It neither assumes an upper bound from monotherapy nor asserts the paper’s approximate schedules are exact optima.

**오식·해석 감사** 원고의 목적식에 반복된 유형 2와 부록에서 투약 중에도 더한 회복량을 바로잡았다. 환자별 처방이나 논문 그림의 수치 재현은 범위 밖이다.

**형식증명 (Lean 4)** 호중구 한계의 등호, 과다 회복 반례와 한 달 전이 보정, 두 단계 최소화의 합성.

**수치·기호 검증 (SymPy)** 도달 가능한 호중구 수 반례, 목적함수 인덱스 차이, 사멸률이 같은 두 층의 전이식.

## 혼합 종양 표본을 분리하는 최소 행 수 · complexity-algorithms-finding-perfect-phylogen-150607675

**완전 증명**  [원문](https://arxiv.org/abs/1506.07675) · Minimum Conflict-Free Row Split, Theorem thm:hard

**등록 범위** Minimum total rows with block OR and no three-gamete conflicts for general binary matrices. Prove NP-hardness. No distinct-row objective substituted.

원고의 3차 그래프 변환 양방향을 재증명해 최소 행 분할의 NP-난해성을 확인했다.

Invoke the classical NP-completeness of three-edge-colouring of simple cubic graphs (Holyer, 1981, DOI 10.1137/0210055, the starting theorem of the paper). A row split partitions new rows into blocks whose coordinatewise OR recovers each input row. Two columns conflict exactly if their supports overlap without either containing the other. A conflict between original columns forces the two exclusive patterns to persist under any split, so in a conflict-free split the two may never co-occur.

Use one row per vertex and three extra marker rows. Columns are edges (endpoint incidence) and three colours (all vertex rows plus the corresponding marker alone). Each vertex sees three mutually conflicting edges, since the graph is simple, and three mutually conflicting colours. Each vertex block needs at least three rows and each marker one. With budget 3 card(V)+3, every block is tight. Consequently every split vertex row has exactly one edge and one colour. If an edge at one endpoint is paired with colour c, the c marker is a c-only witness, so the edge cannot appear without c at the other endpoint. This yields a consistent proper colouring. Conversely from such a colouring put each incident edge with its own colour and keep the markers. Same-kind supports are disjoint and each edge lies inside exactly one colour support, hence no conflict. This is a polynomial transformation. A split is checkable directly, and splitting into singleton bits always gives a polynomial size upper bound (one zero row for an empty block). Thus even the decision version is NP-complete. The proof is a reconstruction of the existing result.

**오식·해석 감사** 행의 총수를 목적값으로 유지했다. 서로 다른 행의 수를 최소화하는 변형은 분리했다.

**형식증명 (Lean 4)** 세 패턴 충돌과 지지집합 포함 관계의 동치, 두 끝점의 색 일치, 총예산의 포화.

**수치·기호 검증 (SymPy)** 완전그래프 K₄ 변환에서 15행의 원자료 복원과 36개 열 쌍의 무충돌 판정.

## 암세포 계통수와 돌연변이 비율 · multi-state-perfect-phylogeny-mixture-160402605

**완전 증명**  [원문](https://arxiv.org/abs/1604.02605) · PPMDP, U, MSAC, MSSC, combinatorial characterization, Appendix thm3

**등록 범위** All complete multistate trees, rational frequency tensors, including zero weights, repeated frequencies. Characterize feasibility and establish NP-completeness even for two samples and binary states.

계통수 해의 특성화와 두 표본의 NP-완전성을 재증명했다. 동률에서 원고의 증명에 생기는 빈틈을 보정했다.

Use complete trees with one introduction of each nonzero state of each character, with zero states at the common root. Attach to each vertex v its actual same-character descendant states Dᵥ, including itself. A sample's cumulative frequency F(Dᵥ) is its subtree mass, since each state is introduced once. Hence subtracting child masses is forced. Conversely if all these residuals are nonnegative, their sum telescopes to the root mass one and their subtree sums recover the cumulative frequencies. Subtract the subtrees of the nearest strict same-character descendants to recover each individual state frequency, including state zero. This proves uniqueness for a fixed tree, also at ties and zero usages. Parent-child cumulative dominance supplies precisely eligible ancestry edges, and consistency of actual descendant labels across adjacent edges gives threading. Conversely a threaded spanning tree with these descendant labels and the sum inequalities gives the same construction. Labels must be actual descendant sets as in the paper's definition, not arbitrary supersets passing a frequency test. A tree and the computed rational sums have polynomial verification size.

The displayed appendix construction silently needs incomparable items. Interpret the stray c in the total as b. For three 2s and target 3 no integer subset works. With ε=1/10, before dividing both coordinates by 6, put (3,3) twice under the root, and under the first put the chain (2,.3),(2,.2),(2,.1). Both samples satisfy every sum inequality. Even if input multiplicities were excluded, equal bins also require care.

Here is a corrected hardness proof from the same classical SUBSET SUM theorem. Remove zeros, sort positive integer weights b₁≤…≤bₜ. Trivial targets outside 0<d<e=Σb can be mapped to fixed yes/no instances from the construction. Use two incomparable bin columns. Their first coordinates are d+1/4 and e−d+1/4, normalized by e+1/2. If equal, use 3/8 rather than 1/4 for the second slack and adjust the common denominator to the sum. Give the larger bin second coordinate 1/4 and the smaller 3/4. The t items have first coordinates (bᵢ+i/(8t²)) divided by that same common denominator, and second coordinates (t+1−i)/(16t²). Use complements for state zero. All entries lie in [0,1] with polynomial bit length. No item can parent a bin by the second coordinate. Items are mutually incomparable by strict opposite rankings. Therefore bins are root children, exhausting both root budgets, and each item must be a direct child of a bin. Total perturbation is at most 1/8 and total second load at most 1/16. A subset of weight d thus fits, as does its complement. Conversely neither integral load can exceed its intended capacity by one, so their fixed sum forces equality. This repairs the reduction without changing the conclusion. The equal-bin 3/8 case only relaxes the second slack by 1/8 and remains strictly below one.

**오식·해석 감사** 같은 무게 2 세 개와 목표 3에서 원고의 변환은 거짓 양성을 낸다. 반례는 증명 과정에만 해당한다.

**형식증명 (Lean 4)** 부모 잔량의 필요충분성, 같은 무게 반례의 질량 부등식, 교란의 순서 보장과 정수 간격 보정.

**수치·기호 검증 (SymPy)** 원고 변환의 동률 반례와 수정한 용량 부등식을 세 소형 사례의 모든 부분집합에서 비교.

## 종양의 염색체외 DNA 복제수 분포 · evolutionary-dynamics-extrachromosomal-4158802201177x

**부분 해결**  [원문](https://doi.org/10.1038/s41588-022-01177-x) · Methods equations 1–15, especially 9 and 11–15

**등록 범위** Retain all moment and fraction branches and H3. Arbitrary copy-dependent fitness and correlated multi-species segregation, stationary and asymptotic law, no assumed finite cutoff.

유계 적합도의 전 시간 분포를 구하고 양성 복제군의 선택 이점이 일정할 때 확률질량 일부가 무한대로 빠져나감을 증명했다.

For a given joint daughter kernel K on nonnegative integer vectors (column sums one) and bounded nonnegative division rates sᵢ, loss of each parent and production of two daughters give the bounded operator A in the record on ℓ¹. Its exponential is positive by shifting by sup s, and total mass has derivative ΣsᵢNᵢ. Normalizing gives the displayed solution and the exact stationarity criterion Aρ=⟨s,ρ⟩ρ. For finite irreducible states, shift by more than the largest rate and apply the primitive Perron theorem to obtain convergence to the normalized positive eigenvector. With two species initially at (1,1), perfectly linked Bin(2,1/2) daughters and independent ones have the same marginals yet joint loss probabilities 1/4 and 1/16. Marginals alone cannot specify the kernel.

The positive-class correction in Eq.11 adds (s−1)ρ₀(1−ρ₀) after summing. The displayed plus in the zero class in Eq.12 repeats it. Subtraction restores mass. Eq.14 assumes initial mean 1. Neutral M₂(t)=M₂(0)+t M₁(0), so a single initial copy contradicts literal Eq.15 at t=0. The two-class closure f=2/(2+t) solves its reduced equation, not the full binomial hierarchy. Its selected interior equilibrium requires positive loss and s(1−υ)>1. Mean growth is strict only where ρ₀ and the mean are positive.

For an exact infinite-state test take one initial copy, division rate 1 for zero and s>1 otherwise, with binomial segregation. On positive states the unnormalized semigroup is exp(st) times the critical branching chain sampled after Poisson(2st) generations, killed at zero. Indeed its generator there is 2s(K−I)+sI. One-copy generating function φ(z)=(1+z)²/4 gives survival q₀=1 and qₙ₊₁=qₙ−qₙ²/4. Thus q decreases to zero and successive reciprocal differences tend to 1/4, giving qₙ∼4/n. The same asymptotic holds with any fixed q₀ in (0,1]. For fixed 0<z<1 the positive generating sum φⁿ(z)−φⁿ(0) is consequently o(1/n), hence so is every fixed positive class. Poisson concentration on (1±ε)2st with exponentially small tails transfers these estimates by squeezing and then sending ε to zero. Positive mass P∼2exp(st)/(st). Total mass N solves N′=N+(s−1)P, so N/P→1 by integration of exp((s−1)t)/t. Hence normalized mass at zero and every fixed positive class tends to zero. There is no limiting probability density on the original count space in this case. This obstruction does not classify general kernels.

**오식·해석 감사** PMC 식 12의 더하기는 총확률을 깨뜨린다. 식 15를 원시 이차 모멘트로 읽으면 초기항이 필요하다.

**형식증명 (Lean 4)** 공동 분리 행렬의 총질량 보존, 0복제군 부호 반례와 보정, 이차 모멘트 초기항.

**수치·기호 검증 (SymPy)** 공동 분리와 독립 분리의 주변분포, 생존 점화식, 식 12와 15의 잔차.

**남은 필수 분기** 임의의 복제수별 적합도와 다종 공동 분리에서의 닫힌 장기 분포 및 수렴 조건.

## 아토피 염증이 가라앉는 자극의 경계 · skin-barrier-homeostasis-atopic-nalpone0019895

**완전 증명**  [원문](https://doi.org/10.1371/journal.pone.0019895) · Methods Model description e177, Table 1, Figs 4–5, S3

**등록 범위** Preserve Eq6, E0, S+ and H1–H3. For both feedback signs classify the steady-state switching diagrams on the whole feedback plane, S≥0, fold at zero and degeneracies, test stability using the paper’s linear criterion.

두 피드백 모형의 소멸 경계를 3차·4차 판별식과 안정성 부호 조건으로 분류했다. 자극이 0인 경계도 따로 판정한다.

Use the corrected last equation of the Methods image e177. Set x=active KLK5, a=δLK kₐ/(k_d+δLK), D=δK C_K+(δK+k)x, E=δL+ax, H=δP C_P+(δP+kP)x, Z=mP kP x/δP*. At every steady state P*=Z/H, P=mP(x+C_P)/H, L=tL F_L/E, complex=kₐxL/(k_d+δLK), K=F_K(x+C_K)/D. Substitution leaves x times R=δK*+a tL F_L/E−k F_K/D equal to zero. Every root with S≥0 and x≥0 reconstructs a unique feasible state. The x=0 branch is always kept. Here F_K=mK+fKS S+fK Z/H. For Model 1 use F_L=mL+fLS S+fL Z/H, for Model 2 use F_L=mL+fL/(C_L+Z/H) with Table 1 fLS=0.

For Model 1 take P=DEH R. For Model 2 take P=DEH(C_L H+Z) R. The latter has degree four, so use the general resultant below, not a cubic approximation. In Model 1 the leading coefficient is strictly positive, and in Model 2 it is likewise positive. These polynomials are affine in S. None of the cleared factors vanish on the physical domain. In either case write P=A(x)−S B(x). On B≠0 the entire fold discriminant is given parametrically by
A′B−AB′=0, S=A/B, x>0.
Equivalently solve Resₓ(P,Pₓ)=0 in S and test the common roots. For a cubic ax³+bx²+cx+d (letters local), use the displayed Δ and x=(9ad−bc)/(2(b²−3ac)) if the denominator is nonzero. If b²=3ac test x=−b/(3a) directly for a triple root. For Model 2 use the determinant of the 7 by 7 Sylvester matrix of the quartic and its derivative (three shifted coefficient rows of P and four of Pₓ). If B=0 require A=0 and keep the vertical equilibrium for every S, testing A′−SB′ directly. This includes common factors rather than cancelling them. At a simple fold require Pₓₓ≠0 and P_S≠0. The lower turn has −Pₓₓ/P_S>0. In a cubic with d>0 the positive double root is necessarily a minimum of P since its remaining linear factor is positive for x≥0.

Explicit feedback-plane test. At S=0 write P=p+fK q+fL r, with p=P|₀,₀ and q,r its parameter derivatives. For x>0 the boundary of persistence through zero lies on
(fK,fL)=((p′r−pr′)/(qr′−q′r),(pq′−p′q)/(qr′−q′r)).
If the determinant vanishes retain exactly solutions of the two original linear equations, using equal augmented and coefficient ranks. Intersect with the feedback range and the following branch tests. These remove negative, unstable and unrelated turns. For example in Model 1 at the HC nominal parameters, multiplying R by 20(1+x)(21x+50)(11x+50) gives
4620x³+(41240−80000fK+88000fL−1869S)x²+(114000−80000fK+400000fL−5500S)x+100000−2500S.
Halving tL gives a physical double root at x=39/10, S=0, fK=7031195027/7909200000 and fL=9743767/395460000. At this point all six steady residuals vanish. The constant characteristic coefficient is zero and the five Hurwitz determinants of the remaining monic quintic are strictly positive. The following independent rational check supplements the recorded certificate.

```python
import sympy as s
x,h,l,k,p,z=s.symbols('x h l k p z')
Y=s.Rational(7031195027,7909200000);Z=s.Rational(9743767,395460000)
v=s.Rational(39,10);u=400*v/(21*v+50)
F=s.Matrix([x*l-2*h,-x*l+h-l/2+(1+Z*z)/2,-x*l+h+10*x*k/(x+50)-x,-10*x*k/(x+50)-k+Y*z,-10*x*p/(x+50)-p/2+10,10*x*p/(x+50)-z/2])
vals={x:v,k:Y*u*(v+50)/(11*v+50),p:20-u,z:u,l:(1+Z*u)/(1+v),h:v*(1+Z*u)/(2*(1+v))}
assert F.subs(vals)==s.zeros(6,1)
q=F.jacobian([h,l,x,k,p,z]).subs(vals).charpoly().all_coeffs()
assert q[-1]==0
assert [s.sign(s.Matrix(n,n,lambda i,j:q[2*i-j+1] if 0<=2*i-j+1<=5 else 0).det()) for n in range(1,6)]==[1]*5
```

Here is an algebraic classification across the plane, expressed by root and sign tests rather than a grid. Use the paper's linear stability convention. Form J by differentiating the six corrected right sides before substituting the reconstructed state. Write det(zI−J)=Σⱼ cⱼ z^(6−j), c₀=1 with out-of-range entries zero. Mark a root stable exactly when all six determinants det(c₂ᵢ₋ⱼ)₁≤ᵢ,ⱼ≤ₖ are positive (Hurwitz). On x=0 test R(0,S)>0 by the original quadratic factor; equality is a threshold, not a claim of nonlinear instability. With mK=0 this recovers the recorded S⁺ when the stimulus slope of R is negative. Otherwise no finite loss crossing from below occurs. Model 2 uses its own F_L(0). On positive roots, sort by x and keep coexistence only where the zero state and a positive stable state coexist. Follow the high stable branch downward in S from the switch at S⁺. Its first ordinary lower turn with the other five eigenvalues strictly stable gives S⁻, using the Hurwitz test of the residual quintic after removing z. Positivity of S⁻ gives reversible switching. Continuation stable through S=0 gives irreversible persistence in the physical half-line. A marginal fold at zero is the boundary, not strict persistence. If no adjoining coexistence interval exists there is no such bistability. Multiple qualifying branches are classified individually. A prior nonzero-frequency loss, simultaneous degeneracy or higher contact is flagged separately rather than forced into a simple saddle-node class.

For completeness these are finite algebraic predicates: split the x axis at zero and the positive roots of A, B, A′B−AB′, A−S⁺B and the numerators of the six substituted minors. On each remaining interval S=A/B is monotone and all signs are constant. Evaluate endpoints separately with the original equations, including stationary vertical lines. Identically zero tests give equality throughout; constant arcs and repeated factors get the direct derivative tests above. Compare the interval images by their endpoint values to count coexisting roots, using the same tests for vertical components in S. Roots cannot escape to infinity at finite S because the leading coefficient is fixed positive. This construction partitions every fixed feedback pair, including the axes, and defines the corresponding semialgebraic regions uniformly by real-root ordering. It needs no assumption that every turn is stable. The classification concerns stationary diagrams in Figs 4–5 and S3, not basins, finite-speed sweeps or global attractors.

**오식·해석 감사** 기존 PAR2 활성화 항의 부호 보정을 유지했다. 원문의 정상상태·선형 안정성 기준이며 실제 환자의 회복을 예측하지 않는다.

**형식증명 (Lean 4)** 삼차식의 중근이 판별식을 소거함을 증명하고 중근 위치와 양의 축에서의 최소 조건을 유도했다.

**수치·기호 검증 (SymPy)** 기존 6차 특성식과 세 발병 문턱에 더해 정상 대조군 삼차식, 판별식, 자극 0에서의 정확한 중근을 검사했다.
