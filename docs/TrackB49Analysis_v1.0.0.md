# Track B 49 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 종양 침윤 속도의 정확한 문턱과 기질 분해율 · tumour-invasion-minimal-wave-speed

**부분 해결**  [원문](https://arxiv.org/abs/2107.11106) · eq:1.3, eq:3.27, conj:3.14 (Conjecture 3.17), eq:3.30, Supplement S2

**등록 범위** For every κ>0 and far-field b in (0,1), resolve the original shooting conjecture, uniqueness and monotonicity, retaining separately the different diffusion and reaction in the catalog statement.

원논문의 추측에 대해 적분 장벽을 이용한 새 논증을 제시한다. 원문 최소 속도는 기질 농도에 대해 엄격히 감소하고 분해율에 대해 비감소한다. 선형 속도 구간의 충분조건도 넓어진다.

### Two different systems

For n=M=1/4 the paper's diffusion coefficient and growth are 3/4 and 3/16, whereas the registered pair is 3/16 and 1/8. No relabeling of time by a constant fixes this. We retain the existing statement. What follows solves the monotonicity and shooting question **for the source equation** only.

### A variational shooting criterion for the paper

Write b for the far-field matrix density, 0<b<1, and κ>0. For the decreasing wave put q=−P/c, s=1/c² and A=log(b/M)/κ. Here P is n' in the rescaled coordinate of the paper, equal to physical flux (1−M)dn/dξ. Its phase equations give
q'=1−(1−n)A', A'=s n F(A)/q, F(A)=1−b exp(−κA).
Hence B'=A, B(0)=0 and q=n−(1−n)A−B. All primes below are in n. At n=0 we require A=q=0. At n=1 we require q=0, M=0.

Call a comparison function U admissible if continuous at zero with U(0)=0, C¹ on (0,1), U'>0, Q=n−(1−n)U−∫₀ⁿU>0 and Q U'≥s n F(U) there. There is **no terminal requirement on U**. We prove that a wave exists iff such a U exists. Thus the exact threshold s* is the supremum over such positive-flux functions of the infimum of Q U'/(nF(U)), and c_min=1/√s*. The quotient formula uses functions satisfying the regularity and positivity conditions before the inequality. Necessity is immediate. Here is a proof of sufficiency which does not assume a wave while designing the barrier.

Start at δ in (0,1) with B(δ)=0 and A(δ)=a in [0,δ/(1−δ)). Integrate while q>0. The (A,B) right side is nondecreasing in the other coordinate. More explicitly, a higher A and B give a smaller q and higher F, hence a higher A' and B'. The start a=0 remains below U and its integral by ordinary comparison on compact subintervals, so survives to 1. A start with q(δ) sufficiently small hits zero before 1, since on any fixed compact neighborhood of δ the numerator s n(1−n)F is bounded below by a positive number and q'=1−s n(1−n)F/q. Interior failure can only occur with q→0 since q−n is nonincreasing, A≤n/(1−n) and bounded positive flux permits continuation. Such failure is open in the starting value by the same small-flux estimate. Survival with positive terminal flux is also open by ordinary continuous dependence, since A' is then bounded at the end. The parameter interval is connected, so a surviving shot with q(1)=0 exists. This includes the case where the first start already has zero terminal flux.

Uniform estimates on these shots are
ℓ n(1−n) ≤ q(n) ≤ min(n,√s (1−n)),
where ℓ>0 is small enough that s(1−b)>ℓ(1+ℓ). Indeed below the lower graph q'<−ℓ while its graph derivative is at least −ℓ, precluding survival. The second upper bound follows by integrating (q²)'≥−2s(1−n) up to 1. Thus A'≤s/[ℓ(1−n)], with A(δ)≤δ/(1−δ), and A'≥√s n(1−b)/(1−n). Passing δ down to zero by compactness on interior intervals gives a solution with A(0)=0, A(1−)=∞, at most logarithmic divergence, B(1)=1 and q zero at both ends. Indeed these estimates control both improper integrals and the derivatives converge by the equations. Reconstruction dξ/dn=−(1−M)/(cq) spans the entire real line by the upper bounds. Direct differentiation gives the original flux equation and Mξ=κ n M/c, so the construction is a wave.

For uniqueness, the difference of two B functions vanishes at each endpoint. At a positive interior maximum the A values agree, the first q is smaller, and hence the second derivative of the difference is strictly positive. This is impossible. Reverse the roles to exclude negative minima. Translation is the only remaining freedom. In the rescaled coordinate near n=1, q/(1−n) tends to the positive root of a(1+a)=s: putting t=−log(1−n) gives da/dt=a+1−s n F/a, with a bounded above and away from zero, so either persistent separation from the limiting root would force departure from these bounds. More precisely 1−F=O((1−n)^ρ) for some ρ>0 by the lower bound on A'. Subtracting the limiting root gives an unstable scalar linear equation with coefficient ≥1 and exponentially decaying forcing, whose bounded solution decays exponentially by backward integration. The phase shift can therefore normalize the coefficient of 1−n to one. Integration of (log M)' in the rescaled spatial coordinate gives a unique finite positive asymptotic shooting coefficient, exactly the one in the source normalization.

### Endpoint, plateau and strictness

Near n=0 put r=q/n and t=log n. Then dr/dt=1−r−s(1−n)F(A)/r. The bounds above keep r in a compact positive interval. If 4s(1−b)>1 the derivative is uniformly negative for sufficiently negative t, impossible. Otherwise r tends to a root of r(1−r)=s(1−b). Indeed at any nonroot the derivative eventually has a fixed strict sign in a neighborhood, preventing recurrent crossings. The connected set of limit points must therefore be a single root. These estimates are uniform for s in compact positive intervals, proving closure at the supremum by the preceding compactness argument.

Take U=−(1/2)log(1−n). Then Q=n/2. It works for s=1/4 at every b and for s=1/[4(1−b)] if b(1+κ/2)≤1: the function y(1−b y^(κ/2)) is nondecreasing on [0,1] in that case. Equivalently 1−(1−n)^(κ/2) is controlled after multiplication by 1−n via the tangent bound (1−n)^(1+κ/2)≥1−(1+κ/2)n. Thus the conjectured regime b≤1/(1+κ), including equality and the minimal speed, follows with the stronger sufficient regime b≤2/(2+κ). No assertion that this new sufficient boundary is necessary is needed. The endpoint b=0 decouples into Fisher's scalar problem with c_min=2, also obtained by the same q proof setting F=1.

The comparison criterion makes s* nondecreasing in b and nonincreasing in κ. For strict increase in b take the threshold solution A for b₁ and use U=tA, t<1 close to 1, for b₂>b₁. Its quotient divided by s* is
t[t+(1−t)n/q] F₁(A)/F₂(tA).
Near 1 choose n/q>4, so for t close enough to 1 the first factor is bounded uniformly above one. Elsewhere the second factor exceeds one uniformly by compactness including n=0. This proves strict improvement.

If s* is strictly below the linear cap, decreasing κ strictly improves s*. To verify uniformity, for the old threshold solution A, A' and A/n tend to a=1−r(0+)≠1/2. Decrease κ, so the quotient strictly improves at every interior point. Near zero replace A by A+ε n sign(1−2a), smoothly tapered to zero change before n=1/2. The derivative in ε of the quotient at n=0 is |1−2a|/(1−b)>0 by the endpoint limits, hence the improvement there is uniform for small ε. Make the perturbation have integral zero by an opposite smooth bump on a compact subinterval away from both endpoints. Thus beyond its support the flux is unchanged. Near 1 also multiply A by 1−ε' with a smooth cutoff rising from 0 to 1 away from the first perturbation. For n sufficiently near 1 the added flux is ε' times a quantity tending to the strictly positive integral of the cutoff times A, while q tends to zero. There the factor (1−ε') times the flux ratio is uniformly above one for all sufficiently small positive ε'. The smaller feedback denominator only helps. On the remaining compact middle interval strict improvement persists for sufficiently small perturbations, as do positive derivatives and positive flux. This proves strict monotonicity away from the linear plateau. Continuity for interior parameters follows from compactness for upper semicontinuity of s*, and the same comparison function for lower semicontinuity since F changes uniformly on [0,∞) and stays bounded away from zero locally in parameters. The b=1 degenerate far field is excluded in the registered question.

### Registered variant

Keeping the extra n in diffusion and subtracting M in growth instead gives A'=s n² F(A)/q and q'=1−(1−n−M)A'. Integration gives q=n−(1−n)A−B+b(1−exp(−κA))/κ. Both the endpoint estimate and the comparison domain require new work. In particular the old lower flux bound cannot be assumed for this different equation.

**오식·해석 감사** 원문 식 1.3과 등록 명제는 확산과 성장항이 모두 다르다. 이 차이를 남겨 두었으므로 등록 문제 전체는 부분 해결이다.

**형식증명 (Lean 4)** 원문과 등록식의 차이, 적분 항등식의 도함수, 비교 부등식 및 장벽의 매개변수 조건.

**수치·기호 검증 (SymPy)** 지수 치환과 적분항, 로그 장벽 및 끝점에서의 곡률.

**남은 필수 분기** 등록된 n(1−M) 확산과 n(1−n−M) 성장식을 그대로 쓴 경우의 전역 사격과 임계 속도.

## 지연된 종양 혈관 성장 모형의 전역 안정성 · stability-hahnfeldt-angiogenesis-time-lags-11053260

**완전 증명**  [원문](https://arxiv.org/abs/1105.3260) · nonlinear, Sta, Ang, Ang2, Ang2tau, Op and Discussion conjectures 1–2

**등록 범위** M-matrix comparison and local stability in Model 1, both positive-equilibrium attraction conjectures with bounded time-dependent lag, Model 2 with and without delay and the stated local exponential criterion. Separate later independent open topics.

등록된 M-행렬 비교와 제1모형 안정성을 증명했다. 추가로 원저자의 제1모형 전역 수렴 추측을 풀고 제2모형의 무조건 수렴에는 주기해로 반례를 제시한다.

### Comparison and positive solutions

Use the componentwise interpretation fᵢⱼ(t,xⱼ(hᵢⱼ(t))) used in the proof of Sta. The printed vector argument would require a different bound. Literally allowing dependence on the entire vector invalidates the statement: in two dimensions use diagonal damping 1, no instantaneous cross terms, and only f₁₂(t,u)=2u₁ with zero lag. The comparison matrix [[1,−2],[0,1]] has a nonnegative inverse yet x₁ grows exponentially. For the componentwise equation take w=B⁻¹1>0. Then aᵢwᵢ dominates the sum of instantaneous off-diagonal bounds times weights plus all delayed bounds times weights. Strict slack survives replacing aᵢ by aᵢ−λ and delayed bounds by exp(λτ) times themselves for sufficiently small λ>0. The maximum of exp(λ(t−t₀)) |xᵢ|/wᵢ over all components and all times since t₀−τ cannot grow past its initial bound. In fact where the running maximum is growing it is attained at the present time and the differential inequality gives a strictly negative derivative almost everywhere, a contradiction by absolute continuity. This proves exponential convergence of every solution. Continuity alone in the general hypothesis is not an existence-and-uniqueness theorem. For the three actual models, the stipulated positive minimum lag permits steps: on each step K solves a linear scalar equation with nonnegative input and bounded coefficients, hence stays positive, finite and bounded below. Then log x solves a linear equation for either Gompertz model and x^(−m) does so with positive forcing for the Richards variant. This proves unique global positive solutions, including histories with earlier zeros.

### First conjecture

Let L=γ+c₀, η=β exp(−p₀/α), D=η−L. Positive equilibrium exists exactly at D>0, with x*=(D/δ)^(3/2), K*=x* exp(p₀/α). Use X=x/x*, Y=K/K*. Then (log X)'=α(log Y−log X), Y'=η X(h)−(L+D X(h)^(2/3))Y. The transformed inhibition in Ang2 must be negative: the printed plus leaves residual 2D at zero. The linear comparison matrix has diagonal α,η and off-diagonals −α,−(η+2L)/3. Its determinant is 2αD/3>0. It is B itself that is an M-matrix, with nonnegative inverse. Strict weighted slack absorbs the quadratic Taylor remainder in a sufficiently small ball.

In fact consider any time after the initial delay window has passed. Bound all recent X and current Y between positive constants l≤1≤u. The target H(z)=ηz/(L+D z^(2/3)) is increasing and lies strictly between 1 and z except at 1. This follows on writing z=w³ from the factorizations in the proof file. Each scalar relaxation thus preserves [l,u], by steps, for any of the allowed time-varying delays. This also proves Lyapunov stability. Write a=liminf X and b=limsup X. They are finite and a>0. Bounded lag, the strictly positive lower bound on the relaxation rate for Y and integration of the scalar equation give liminf Y≥H(a), limsup Y≤H(b). The log equation similarly gives a≥liminf Y and b≤limsup Y. Consequently a≥1 and b≤1. Thus every positive trajectory converges to equilibrium, including convergence of the history segments. Here global attraction means the pointwise positive-equilibrium attraction used in the paper, without uniformity over initial data approaching extinction. For treatment perturbations tending to zero the locally exponentially stable estimate yields local attraction for sufficiently late starts: the perturbing log inputs are additive, the fundamental response is bounded by C exp(−λt), and the local quadratic remainder is absorbed by taking the neighborhood small. More explicitly the sup norm is bounded by the homogeneous estimate plus C/λ times the sup input and a small Lipschitz constant times the history sup. Choose this last coefficient below 1/2, close the ball by continuation, and take a limsup in the same convolution to obtain zero.

### Second conjecture

Let A=α(β−γ−c₀)>0, d=2A/3. The equilibrium has x*=((β−γ−c₀)/δ)^(3/2) and the same K*/x*. Without lag the coercive energy (u')²/2 + A[3(exp(2u/3)−1)/2−u] has derivative −α(u')². The only invariant set at zero derivative is the origin. Thus the undelayed assertion holds, with the sign and integral hypotheses of B valid on both half-lines.

For delayed Model 2 take α=1, β−γ−c₀=3√2/2, for example γ=c₀=1, δ=1 and p₀=1. At τ=9π/4 the printed strict inequality Op holds, but λ²+λ+√2 exp(−λτ)=0 has λ=i. Exponential stability would imply exponential decay of the linearized solution by differentiation of the finite-time flow, impossible. Conversely for **constant** lag and any α,d>0 the exact exponential stability interval is 0≤τ<arctan(α/ω)/ω, where ω is the unique positive solution of ω⁴+α²ω²=d². Indeed the two imaginary equations require cos(ωτ)=ω²/d and sin(ωτ)=αω/d. At every such crossing the real part of the inverse root velocity is (2ω²+α²)/d²>0. Roots in the closed right half-plane are uniformly bounded by the characteristic equation, zero is excluded, and the zero-delay polynomial is stable. The argument principle and the linearized stability theorem for smooth retarded equations give the stated strict interval. No such constant-lag formula is asserted for general variable lag.

Even global convergence under the delayed interpretation of the second conjecture fails. Here are details giving nonconstant periodic solutions, so no inference from linear instability alone is needed. Keep the preceding coefficients and seek u(t)=ε v(ωt), with phase lag θ=ωτ. Divide the second-order equation by ε. The operator on real 2π-periodic H² functions into L² is
ω²v″+ωv′+A(exp(2εv(·−θ)/3)−1)/ε,
extended smoothly in ε at zero by its power series. It is continuously differentiable jointly, since H² embeds in C¹ and translation can be differentiated once into L². Set v=cos+w with both first Fourier coefficients of w zero. At (ε,w,ω,θ)=(0,0,1,9π/4) the operator vanishes. The w derivative maps the complement invertibly onto itself: its Fourier multiplier −j²+ij+√2 exp(−ijθ) vanishes only at j=±1 and grows quadratically. The real and imaginary first-harmonic coefficients for variations of ω,θ are the columns (−2,1) and (−1,−1), up to common normalization, with determinant 3. The implicit function theorem gives small nonzero periodic solutions at nearby constant delays, still satisfying Op. Reconstruction v_logK=u+u'/α and exponentiation yield positive periodic solutions of the original model. These satisfy Burton's hypotheses on the restoring and damping functions. Thus for the paper's meaning of attraction to the positive equilibrium the delayed conjecture is false. This does not rule out a compact attractor containing cycles. Independent suggestions in the final item on extinction and a full periodic-orbit classification are not prerequisites for the registered stability result.

**오식·해석 감사** 제1모형 로그 변환의 억제항 부호와 역행렬 설명에 오류가 있다. 제2모형의 지연 상한 정리도 원고대로는 성립하지 않는다.

**형식증명 (Lean 4)** 평형 안쪽으로 향하는 부등식, 부호 오류, 지연 9π/4의 순허수근 조건.

**수치·기호 검증 (SymPy)** 혈관 반응의 도함수, 진동수와 위상의 야코비안, 에너지 미분.

## 면역 반응이 늦어질 때 종양 소멸 시간 · effects-delayed-immune-response-tumor-12083855

**부분 해결**  [원문](https://arxiv.org/abs/1208.3855) · eq:KPcells, eq:KPil, jump matrix ν, propensities 1–6, fig:C0.035-pdf

**등록 범위** Hybrid count process with delayed recruitment, quantitative finite-time mass and sensitivities, stochastic eradication times and heuristic bifurcation versus deterministic persistence.

양의 동원율에서 지연이 유한하면 이 확률 모형은 결국 확률 1로 소멸한다. 지연이 바꿀 수 있는 유한기간 내 소멸 양상과 구분된다.

The jump columns use order (T,E), not the reversed order in one sentence. Multiplying by the propensities gives the conditional tumor drift in the certificate. The quadratic death involves T(T−1), not T². The ODE with positive initial tumor stays strictly positive at each finite time by the multiplicative equation. In the hybrid process zero is absorbing for T even if recruitments are pending.

For all positive rates in the paper with fixed finite delay θ, bound T pathwise by a birth-death chain Z with birth r₂z and competition death r₂ b z(z−1)/V, omitting immune deaths. Couple matching jumps at equality, allowing additional tumor deaths there. Nearest-neighbor jumps preserve order. The chain is nonexplosive by domination of births by a linear pure birth chain. Its reversible weights on positive integers have consecutive ratio V/[b(z+1)], hence are summable and Z returns to one almost surely. Recruitment initiations have locally finite intensity cT. Effector births have at most linear rate p_E E plus those delayed arrivals, and continuous I has bounded forcing on each compact sample path. These bounds also justify nonexplosion of the coupled process.

At a visit to Z=1 before extinction, T=1. Use a window of length L=θ+2. In a graphical construction require no potential Z birth during the window, a recruitment initiation in its first unit while still alive, survival of the resulting effector through the last unit, and at least one potential kill from this effector during that last unit. These independent fresh marks have joint probability at least exp(−r₂L)(1−exp(−c))exp(−μ_E L)(1−exp(−p_T/(g_T V+1)))>0. An earlier kill is already success. The construction uses initiation followed by fixed delay as in the paper, with each effector's independent death clock. Other effectors or queue entries cannot prevent this event. Restart at Z=1 after each disjoint window. Conditional survival contracts geometrically in the number of attempts, proving eventual extinction. This rules out a transition in infinite-horizon extinction probability, not a finite-horizon heuristic bifurcation. For the specified initial state with an empty queue there is no extinction before the first possible arrival, whereas any later time permits a strictly positive probability. At c=0 with no initial effectors the singleton cannot die, so positivity matters.

**오식·해석 감사** 그림의 P(T(t)=0)는 흡수 시각의 누적분포다. 일별 확률은 그 차분이다.

**형식증명 (Lean 4)** 개체수 과정의 정확한 순간 변화율, 마지막 세포의 경계와 생존확률 수축.

**수치·기호 검증 (SymPy)** 점프 행렬과 평균장 식의 차이, 양의 사건 확률.

**남은 필수 분기** 논문의 유한기간 종양량과 민감도, 지연별 소멸 분포의 정량적 비교 및 경험적 전환.

## 발암 모형에서 구별할 수 있는 매개변수의 수 · parameter-identifiability-redundancy-class-s-nalpone0008520

**부분 해결**  [원문](https://doi.org/10.1371/journal.pone.0008520) · PMC2797326, Eqs 1–3, Tables 1–3 and Discussion

**등록 범위** General and simpler models, upper identifiability bound, parameter combinations, numerical Hessian evidence and sharpness versus local rank.

수치 헤시안의 오차를 원소별로 제한할 때 식 2의 √w 배는 일반적으로 부족하다. 차원 w 배가 최선이다.

If all laws factor through smooth combinations G with Jacobian J, the log likelihood score is Jᵀ times the score in G. Taking expected outer products gives Eq. 1 under standard differentiability and score-centering hypotheses. The second derivatives of G in the alternative Hessian derivation cancel only after expectation. The Fisher rank is at most rank J and equals it if the reduced information is positive definite on the range of J. This says nothing by itself about global injectivity.

For two symmetric w by w Hessians with entry errors at most δ, every unit-vector Rayleigh quotient changes by at most δ(∑|xᵢ|)²≤wδ. Min-max gives the corrected bound for ordered eigenvalues. Taking H=0 and the approximation δ times the all-ones matrix gives largest displacement wδ exactly, already contradicting the printed √w coefficient for w=2, including δ=10⁻¹⁰. Sorting absolute magnitudes can instead use singular values with the same norm bound. Numerical eigensolver error is additional. This addresses the audit of sharpness and cannot establish that any published rank changed.

**오식·해석 감사** 식 1은 점수 평균이 0인 정칙 모형에서 정당하다. 식 2의 오차를 고쳐도 실측 순위가 자동으로 바뀌는 것은 아니다.

**형식증명 (Lean 4)** 2차원 반례와 임의 차원의 행합 상한.

**수치·기호 검증 (SymPy)** 정보행렬의 영공간, 섭동행렬의 고윳값.

**남은 필수 분기** 모든 불안정성 유형에서 생물학적 조합의 최대 개수와 그 상한 달성 여부.

## 입자선 치료 모형의 정지 거리 적분 · approximate-analytical-solution-bethe-41598017105540

**부분 해결**  [원문](https://doi.org/10.1038/s41598-017-10554-0) · PMC5574894, Eqs 1–12, Figs 4 and 7

**등록 범위** Analytical range and dose for protons 50–350 MeV and carbon ions 100–600 MeV per atomic mass unit, stopping endpoint, relativistic transformation and heterogeneous media.

식 8의 정지 거리 적분은 경로 안에 로그의 영점이 있어 보통의 이상적분으로는 발산한다. 식 9의 원시함수는 극점을 건너지 않는 구간에 쓸 수 있다.

For A,B>0 and v₀>v*=1/√B, ln(Bv²) has derivative 2/v* at its zero. Thus the integrand in Eq. 8 has positive simple-pole coefficient 1/(2AB²). In the scaled variable w=√B v the kernel on 1<w≤2 dominates 1/[3(w−1)] since ln(w²)≤w²−1≤3(w−1). The upper side diverges positively and the lower side negatively. Equality v₀=v* still has one-sided divergence. Below v* the algebraic integral has the wrong sign for a positive range. The physical branch of the slowing equation approaches the positive limiting speed asymptotically. Multiplying by the positive relativistic factor in Eq. 11 cannot remove an interior pole below c. The therapeutic initial speeds in the paper with water I=75 eV exceed v*, since β*²=I/(2mₑc²) is below 0.0001 whereas even 50 MeV per nucleon gives β² above 0.09 using Eq. 3.

For any cutoff v_c strictly between v* and v₀, positive traveled distance in the primed coordinate is F(v₀)−F(v_c) with F(v)=Ei(2 ln(Bv²))/(2AB²). This is the oriented integral of the negative velocity derivative after reversing endpoints. Piecewise constant layers may use separate primitives only on admissible speed intervals with continuous interface velocity. The audit of the endpoint does not supply a physical terminal model or invalidate all comparisons in a finite energy window.

**오식·해석 감사** 속도 감소에 따른 부호와 적분 경계를 함께 바꿔야 한다. 주값을 실제 유한 정지 거리로 해석할 수 없다.

**형식증명 (Lean 4)** 무차원 속도 1 근방에서 역거리 하한과 구간 합의 항등식.

**수치·기호 검증 (SymPy)** 극점의 양의 잔차와 각 구간에서 지수적분 원시함수의 미분.

**남은 필수 분기** 저속 종단 모형의 접합 및 비균일 조직에서의 실제 에너지 침적과 선량 추정.

## 세포 재프로그래밍이 한 경로로 보이는 조건 · cellular-reprogramming-dynamics-follow-simple-150503889

**부분 해결**  [원문](https://arxiv.org/abs/1505.03889) · Figures 1E–G, SI Cellular Identity Landscape, eq:heat-bath

**등록 범위** Projection onto starting and ending states, other projections, locked factors, stochastic coordinate updates and the observed approximate collapse, including varying kinetics.

출발형과 도착형의 공통 인자를 고정하면 서로 다른 발현 순서가 한 직선에 겹칠 수 있다.

With full column rank, DΞ is identity and J is the orthogonal projector onto the pattern span. Rank deficiency makes the printed inverse undefined. Energy per factor of the basin is −mᵀa/2 and cannot detect changes in ker D. For three factors and patterns (1,1,1),(1,−1,−1), a=((2x+y+z)/4,(2x−y−z)/4). Locking x=1 forces the segment since the two coordinates sum to one and both are nonnegative. Either order of flipping y and z leads through the same midpoint with distinct full states. At finite inverse temperature every permitted update has strictly positive probability in Eq. heat-bath. Unlocking x therefore also permits the point (0,−1). In general an exact affine coordinate sum is preserved over all free spins iff the corresponding row sum of D vanishes on every free coordinate and the fixed contribution is one. Necessity follows by subtracting two states differing in one sign. This is a structural condition on the projection, independent of the empirical approximate trend.

**오식·해석 감사** 논문의 근사적인 경로 집중을 개별 세포의 정확한 경로 유일성으로 확대할 근거가 없다.

**형식증명 (Lean 4)** 한 직선에 놓이는 정확한 조건과 다른 발현 상태가 같은 점에 겹치는 예.

**수치·기호 검증 (SymPy)** 투영행렬의 대칭성과 멱등성, 서로 다른 두 중간 상태와 직선 밖의 예.

**남은 필수 분기** 고차원 자료에서의 경로 집중 정도와 장벽 통과 시간, 재프로그래밍 단계별 동역학.
