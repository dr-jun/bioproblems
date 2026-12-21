# Track B 47 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 종양 괴사핵이 생기는 두 문턱과 진행파 · tumor-growth-necrotic-core-obstacle-230900065

**완전 증명**  [원문](https://arxiv.org/abs/2309.00065) · Sections 3–4, thm:3.1, thm:3.2, eq:46, dRdt, invitrothm and invivothm

**등록 범위** Section 3 symmetric one-dimensional obstacle profiles, both threshold equalities and long-time traveling wave. Include the distinct Section 4 nonzero exterior density existence claims in both nutrient cases.

괴사핵 출현 전후와 두 경계 등호를 분류하고 진행파 극한을 유도했다. 외부 밀도가 허용되는 두 영양 모형의 존재성도 별도로 논증했다.

**Symmetric evolution.** Use the paper's one-dimensional step rates. Put q=√λ, a=√n_c in (0,1), α=√(g₋/(g₋+g₊)), w=1−α and h=ċ/c_B in (0,1), where ċ denotes the nutrient threshold. With no core the nutrient is c_B cosh(qx)/cosh(qR). Its centre reaches threshold at R₀=arcosh(1/h)/q. Below and at R₀ pressure is g₊(R²−x²)/2. Above R₀ let X=arcosh(h cosh(qR))/q. Integrating −p″=G with symmetry and endpoint zero gives
2p(x)=(g₊+g₋)(R−X)²−g₋R²+g₋x²−(g₊+g₋)(|x|−X)₊².
It stays positive in the interior precisely when X<wR, with contact only at zero for equality: on [0,X] it increases and thereafter is concave down to zero. The ratio cosh(wqR)/cosh(qR) strictly decreases from 1 to 0 by log differentiation, and at R₀ exceeds h. Its unique h crossing R₁ is thus greater than R₀. Values of G at isolated threshold points do not change the integrated solution.

With core radius r>0, put L=R−r. The Neumann solution for the core is proportional to cosh(aqx). Matching logarithmic derivatives at r gives β=a tanh(aqr), not a tanh(qr). For q=2, a=1/2 and r=log 2, the actual ratio c′/(qc) is 3/10 and the printed one 15/34. The corrected ratio implies a rim nutrient proportional to cosh(qy+d), y=|x|−r, d=atanh β, normalized at y=L to c_B. The pressure on the rim must be
2p/(g₊+g₋)=α²y²−(y−wL)₊²
by zero value and slope at the interface and zero outer pressure. It is strictly positive inside. The switch point wL is strictly outside the core, proving strict inclusion in the nutrient-deficient set (the core itself has p=0 and negative growth). Thus cosh(wqL+d)/cosh(qL+d)=h. For each r this ratio strictly decreases from one to zero as L increases. With U=tanh(qL+d), V=tanh(wqL+d),
dL/dr=−[(U−V)/(U−wV)](a²−β²)/(1−β²) lies strictly between −1 and 0.
Hence r+L strictly increases from R₁ to infinity, giving existence, uniqueness, r increasing, L decreasing and L tending to the positive width determined by d=atanh a. This direct argument does not infer monotonicity from endpoint values. Monotonic nutrient and the sign change of G rule out any other interior contact component: at a contact the derivative vanishes, and a positive interval bounded by two contacts cannot be convex throughout the low-nutrient region. Contact in a strictly positive growth interval violates the obstacle inequality.

Before the core, R′=g₊R−(g₊+g₋)X with X=0 below R₀. Since X≤wR this is bounded below by (g₊+g₋)α(1−α)R. Thus every positive starting radius reaches R₁ in finite time if not already there. Afterwards R′=(g₊+g₋)α(1−α)L, continuous at R₁ and bounded below by the positive limiting speed. Therefore R,r diverge, r′ tends to the same speed v since L′(r)→0. In the translated frame the explicit pressures and rim nutrients converge locally, and the normalized core cosh ratio tends to exp(aqy). At fixed y<0, the time since passage of r tends to −y/v by bracketing with speeds v±ε. The density therefore tends to exp(g₋y/v), equals one inside the rim and zero outside, away from the moving jump. These are the traveling profiles with speed v.

**Separate nonzero exterior-density existence problem.** Use the paper's ignition G and increasing consumption ψ. Put Q=√ψ(1). Take edge nutrient C in a compact interval [C₀,c_B] with C₀>ċ and tentative speed s>0. In the left half-line use n(x)=exp(g₋x/s). The positive solution of u″=ψ(n)u with limiting data (1,0) at minus infinity is obtained by iterating u(x)=1+∫_{−∞}^x(x−t)ψ(n(t))u(t)dt. The iterates converge uniformly on x≤0 for s in positive compact intervals: the kernel is bounded by the integrable majorant (−t) sup|ψ′| exp(g₋t/s_max), giving factorial bounds by ordered integration. Differentiation gives continuity in s. The ratio D=u′(0)/u(0) lies in (0,Q) by the Riccati equation D′=ψ(n)−D² and comparison. Normalize the left solution to the rim value at 0.

Write H(x)=cosh(Qx)+(D/Q)sinh(Qx). In a rim of trial width l the nutrient is C H(x)/H(l). Determine l by
∫₀¹(1−t)G(C H(tl)/H(l))dt=0.
The argument strictly decreases with l for t<1 by monotonicity of H′/H. The integral passes from strictly positive to negative, strictly decreasing once the switch lies inside, as the negative interval expands. Continuity follows by dominated convergence since the switch has measure zero. This proves a unique width and continuous dependence even for D in [0,Q]. The solution has left nutrient below threshold, so the imposed left density was consistent. The integrated pressure is positive inside, first convex then concave with the prescribed terminal zero. Its outward flux l∫₀¹G dt is positive, since the zero weighted integral and a single strict sign change imply a positive unweighted integral. Divide by 1−n_R to define the new speed. Compactness of the C,D rectangle gives uniform positive lower and finite upper bounds independent of s. With C=c_B, the intermediate value theorem gives a speed fixed point, and the exterior density is n_R exp(−G(c_B)y/s) at distance y≥0. This proves the in vitro case.

For in vivo use the first small-density condition of the paper, M=√(1+ψ(n_R)), C₀=c_B/[M(M+Q)]>ċ. This includes n_R=0. The admissible n_R below the supremum satisfy it by monotonicity, even if the strict conditions do not have a largest element. On the product of the speed interval just constructed and continuous trial exterior nutrients h(y) in [C₀,c_B], use C=h(0), set n(y)=n_R exp(−∫₀ʸG(h(t))dt/s), and take the new exterior nutrient U solving
−U″+(1+ψ(n))U=c_B, U′(0)=A U(0), U(+∞)=c_B, A=H′(l)/H(l)∈(0,Q].
On [0,J] impose U(J)=c_B. The positive potential with Robin condition gives uniqueness by the energy identity and existence by linear shooting. Comparison bounds U above by c_B and below by c_B/M² times [1−A exp(−My)/(M+A)], hence by C₀. Uniform second derivative bounds and bounded values yield local compactness. The limits tend uniformly to c_B at infinity: 0≤c_B−U satisfies (−∂²+1)(c_B−U)≤c_B ψ(n)≤K exp(−by) with b=G(ċ)/s_max>0. Compare with a sufficiently large multiple of exp(−ηy) for 0<η<min(b,1), using value bounds at both ends. This also proves uniqueness of the limit by comparison. The derivative is nonnegative by differentiating the equation (right side −ψ′(n)n′U≥0 for the derivative equation), positive at zero and tending to zero at infinity by bounded second derivative and convergence. It is strictly positive at finite points by the strong maximum principle. Local compactness plus the uniform tail gives compactness in the sup norm. Uniqueness and passage to local limits give continuity in h and s. Thus the map sending (s,h) to the new speed and U has a fixed point by Schauder on this closed bounded convex product in ℝ times bounded continuous functions. The Robin condition matches derivatives; values agree at the fixed point. All pressure, speed, density and nutrient conditions follow. This argument proves existence under the stated sufficient assumptions without asserting necessity of the threshold or uniqueness of the wave.

**오식·해석 감사** 원고 eq:46의 tanh 인자는 중심의 소비율을 포함해야 한다. 엄격부등식으로 정의된 외부 밀도 문턱은 상한으로 해석했다.

**형식증명 (Lean 4)** 압력 경계와 전진 부호, 미분계수의 양수 분해, 경계 농도 하한, 쌍곡탄젠트 계수의 불일치.

**수치·기호 검증 (SymPy)** 중심 대칭해의 미분, 임계점의 정확한 압력·속도와 교정 전후의 유리수 비교.

## 괴사 종양 층의 평형과 경계 진동 · necrotic-tumor-growth-analytic-approach-11042445

**완전 증명**  [원문](https://arxiv.org/abs/1104.2445) · stationary, condition1, condc, linstat, thm_main and Outlook

**등록 범위** All positive parameters with nutrient ratio strictly between zero and one, every periodic stationary linearized mode including translations, pure sine data and vanishing amplitudes. Discuss bifurcation as requested.

평행 이동을 포함해 주기적 선형 정상해 전체를 분류했다.

Write B for supplied nutrient, T for the consumption threshold, 0<T<B, and take μ and both tensions positive. With z measured from the lower flat edge, nutrient S=B cosh z/cosh d and pressure P=μ(B−S)+μT(z²−d²)/2 satisfy the interior equations, upper values and lower Neumann conditions. The upper pressure derivative fixes tanh d/d=T/B uniquely: the ratio decreases from 1 to 0 since sinh d cosh d>d. The remaining lower condition fixes c=μB(1−cosh d+d sinh d/2)/cosh d>0 since the bracket vanishes at zero with derivative (d cosh d−sinh d)/2>0. Translation of both edges is free within the strip geometry.

Use Eulerian perturbations u,v rather than the flattening map. For each sine or cosine mode k≥1 write A,C for the lower and upper displacements, s=B/cosh d and q=√(1+k²). The flat normal derivatives have no tangential terms. Differentiating the displaced boundary values gives u′(0)=−As, u(d)=−CB tanh d, v′(0)=μ(s−T)A, v′(d)=μ(B−T)C and v(0)=γ₁k²A, v(d)=γ₂k²C. Thus
u(z)=As sinh(q(d−z))/(q cosh(qd))−CB tanh(d) cosh(qz)/cosh(qd).
Set l=−μTA, h=μ((B−T)C+u′(d)). Then
v(z)=[h cosh(kz)−l cosh(k(d−z))]/[k sinh(kd)]−μu(z).
Indeed v+μu has second derivative k²(v+μu) and derivatives l,h at the ends. These solutions are unique before imposing the two pressure values. To return to the source coordinates add (A+(C−A)z/d) times S′ or P′ respectively. Define Mₖ(A,C)=(v(0),v(d)). The full solution is the kernel in the record separately for sine and cosine, with arbitrary superposition over admissible k. This avoids ratios such as 0/0 for pure sine data. For k=0 differentiate the flat family: a width change must vanish by the nonzero derivative of tanh d/d; only translation remains. Completeness follows from Fourier projection and uniqueness of each boundary problem. For fixed tensions only finitely many modes survive: u endpoint values are bounded for unit data, h=O(k), l=O(1), so Mₖ is bounded while the tension diagonal grows quadratically.

For A=C=1 the explicit formulas give k v(0)→μ(T−s) and k v(d)→μ(B−T): use q−k=1/(q+k), exponential decay of inverse cosh and coth(kd)−1, and u′(d)=−As/cosh(qd)−CBq tanh d tanh(qd). Since sinh d>d both limits are positive. This recovers positive tensions vanishing as k⁻³ for sufficiently large equal-amplitude modes. Singularity is only a necessary linear test for a differentiable nonflat branch with nonzero first variation after removing translation. Existence of a nonlinear branch would require additional analysis; the registered final request is to compute the linearized solutions and comment on bifurcation.

**오식·해석 감사** 원고의 진폭 비율에서 0으로 나누는 경우까지 행렬식으로 다뤘다. 원고 Outlook의 비선형 가지 존재는 등록한 선형 문제와 구분한다.

**형식증명 (Lean 4)** 2행 2열 행렬식과 비자명한 해의 동치, 한쪽 진폭이 0인 경우와 양쪽 경계 유량식.

**수치·기호 검증 (SymPy)** 평평한 해의 압력, 영양분 섭동의 혼합 경계조건, 조화함수의 양 끝 미분값.

## 배아줄기세포 발현 변동의 두 원인 · dynamic-heterogeneity-dna-methylation-olcel201406029

**부분 해결**  [원문](https://doi.org/10.1016/j.molcel.2014.06.029) · PMC4104113, ufd1, Figs 2, 4 and 5

**등록 범위** Separate state mixing from within-state bursts including zero weight and identical laws. Preserve dynamics and regulation by methylation and 2i.

정확한 전사체 수 분포에서 구별 가능한 혼합 성분을 복원하고 정적 관측으로 전환 속도를 정할 수 없는 이유를 밝혔다.

The source count law gives b=(1−p₀)/p₀ and generating function in the record for r>0, 0<p₀≤1. Differentiation yields mean rb and variance rb(1+b). Conditional variance gives the two contributions. For a finite exact mixture, merge identical pairs and discard zero weights. Its generating function has nearest positive singularity at 1+1/b_max if a positive b occurs. Positive coefficients prevent cancellation. Multiplying by (1+b_max(1−z)) to the power of the largest r at that singularity and taking the limit from below recovers its weight. The growth exponent itself is the log-growth ratio against −log(1+b_max(1−z)). Subtract the recovered term and repeat. A remaining constant is the aggregate of point masses at zero with r unidentifiable. Thus the mathematical components are unique up to labels in the ideal model, even if their means coincide. This argument is about an exact law, not noisy histograms.

For two-state switching with positive rates a,c, the stationary probabilities (c,a)/(a+c) are unchanged by common acceleration. If a state indicator can be observed, its centered correlation at lag t is exp(−(a+c)t) by the two-state forward equations. Thus one positive lag and the weights recover both rates under this observation assumption. A zero rate can trap a state, and with both rates zero every mixture is stationary. These examples explain why the marginal law alone cannot determine the observed switching mechanisms.

**오식·해석 감사** 평균이 같은 두 상태도 분산은 다를 수 있다. 혼합 성분과 실제 세포 상태의 일대일 대응은 가정이다.

**형식증명 (Lean 4)** 분산 분해와 상태 간 분산의 양수 조건, 전환율의 공통 배율이 정지분포에 남지 않음.

**수치·기호 검증 (SymPy)** 음이항 생성함수의 두 모멘트와 전환율 행렬의 시간 배율.

**남은 필수 분기** 실제 시간 영상에서 상태 전환과 전사 잡음의 동시 추정, DNA 메틸화와 2i의 조절 기전.

## 같은 자극에도 세포마다 사멸이 갈리는 문턱 · fractional-killing-arises-variability-252msb20145584

**부분 해결**  [원문](https://doi.org/10.15252/msb.20145584) · PMC4461398, EQ1–2, Fig 1D, Methods m1–m2

**등록 범위** Peak caspase and timing, threshold fitting, equality and fractional response to perturbations. Keep the mechanistic question distinct from classifier error.

사멸 판정 문턱을 하나의 값으로 강제하지 않고, 오차를 최소화하는 전체 구간을 순서통계량으로 구했다.

Within the fitted activation interval, differentiate the lagged quadratic ratio. For k>0 and θ>0 the peak test x≥θ is equivalent to τ≥t₀+θ/(2k); k=0 or τ≤t₀ cannot reach it. At θ=0 even x=0 is tied. The strict response fraction is the probability above threshold, with the mass at equality added only by the inclusive convention. No independence between k, lag and duration is needed.

Let m be the number of survivors. Subtracting the two hinges gives x−θ, hence the pooled loss equals a constant minus mθ plus Σ(θ−x)₊. Its left and right slopes count strictly smaller and no larger observations, respectively, minus m. The entire minimizing interval is [x_(m),x_(m+1)] in one-based pooled order, using −∞ and +∞ for absent endpoints and intersecting with the physical nonnegative axis. This handles empty classes, repeated values and either convention for the Heaviside value at zero. Zero loss requires every survivor score at or below every death score. It does not force correct deterministic labels when both classes share a score.

**오식·해석 감사** 분류 오차가 0이어도 동률에 대한 실제 판정 규칙은 별도로 필요하다.

**형식증명 (Lean 4)** 양의 문턱과 시간의 동치, 두 표본의 손실 0 조건과 꺾이는 점의 항등식.

**수치·기호 검증 (SymPy)** 지연점에서의 연속 미분과 동률·단일 부류를 포함한 소형 자료의 최적 구간.

**남은 필수 분기** 세포별 단백질 변동에서 사멸이 발생하는 생화학적 인과관계와 자극별 실제 예측력.

## 두 암세포 집단의 상호작용을 식별하는 조건 · designing-experimental-conditions-use-lotka-220908402

**부분 해결**  [원문](https://arxiv.org/abs/2209.08402) · dSdt, dRdt, substitution and structural and practical identifiability sections

**등록 범위** Original sign classes, component observations and total volume, known initial conditions, single, sequential and parallel designs, eight noisy sampling times and synthetic experiments.

연속 관측의 식별 조건을 행렬 계수로 분류했다. 두 집단이 같은 양으로 움직이면 경쟁과 상호이익을 구분할 수 없는 경우가 있다.

Assume positive carrying capacities (division at zero is undefined). Along any positive observed component its logarithmic derivative is linear in the three coefficients on the right, using all times and all runs in that design. For S form rows (1,−S,−R); for R interchange S and R. The coefficients in each block are unique exactly at rank three in the interior: two independent row differences recover the two slopes and then the intercept. Otherwise any small perturbation in a null direction preserving the signs of intercept and self-slope gives an alternative model with the same trajectory by ODE uniqueness. Convert slopes back by K=r/a and γ=b/a with the corresponding notation per block. A zero growth rate makes the corresponding K and γ invisible. An absent population provides no logarithmic derivative and hides interactions with it.

In the single mixed design noncollinearity suffices. With equal initial volumes and equal growth rates, K=(1+h)K₀ and both interaction coefficients h, the diagonal obeys the same logistic law for every h>−1. Hence opposite signs are possible even with both components observed. A sequential pure run with two distinct positive values fixes each self-law, then a mixed value with both components positive fixes each interaction. A parallel design needs full rank after stacking, not simply several mixtures on a fixed-total line. For the source uniform multiplicative 5 percent noise, two positive predictions x≤y have overlapping possible observations precisely when 19y≤21x. Apply this coordinatewise at days 7,14,…,56 in each design for the exact deterministic indistinguishability test. This does not reproduce posterior widths, and total-only observation loses even the label distinction with equal initial volumes by exchange symmetry.

**오식·해석 감사** 원고의 미분값 나눗셈에는 분모 조건이 필요하다. 특수 초기값의 반례가 일반적인 식별성을 부정하지는 않는다.

**형식증명 (Lean 4)** 독립인 두 차분의 유일성, 부호가 달라도 같은 궤적이 되는 예와 5% 잡음 구간의 중첩.

**수치·기호 검증 (SymPy)** 순차 설계와 동시 설계의 행렬식, 대각선 궤적과 관측오차의 경계.

**남은 필수 분기** 세 설계의 실제 사후분포 및 세포 자동자 자료에 대한 수치 추정의 재현과 총량만 관찰하는 일반 경우.

## 난소암 줄기세포에서 두 억제 경로의 상호작용 · mathematical-bimodal-epigenetic-control-mir-nalpone0116050

**부분 해결**  [원문](https://doi.org/10.1371/journal.pone.0116050) · PMC4278842, Model equations 1–11 and Fig 3

**등록 범위** Full six balances, interaction and bistability of k5 and K4, original authors’ combined treatment efficacy conjecture.

두 억제 매개변수가 모두 낮아지면 가장 높은 miR-193a 평형에서 c-KIT가 감소하는 조건을 증명했다.

Use the paper's six balances. Set x=R_m, u=k₅, v=k₆, M=k₃/δP, A=(kₘ₁+δem)/(k₁δem) and B=(kₘ₂+δmc)/(k₂δmc) with positive rates. At equilibrium R_em=k₁Ex/(kₘ₁+δem), R_mc=k₂Cx/(kₘ₂+δmc), P=ME. Substituting gives the free transcripts and F in the record. Every positive root reconstructs an equilibrium and conversely. Clearing the three positive linear denominators yields a quartic with negative leading coefficient. Since F(0)>0 and F→−∞, a largest positive root exists. Multiple positive roots can only coalesce at F=F′=0.

For positive x, decreasing u decreases E and strictly increases F by both reduced consumption and relief of inhibition. Lowering K₄ also strictly increases F if E>0. Hence either strict improvement with the other nonworsening raises F above zero at the previous largest root. Continuity then gives a strictly larger new root. Since C strictly decreases in x, the new largest-root state has less free c-KIT transcript. This is an ordering of equilibria. It does not assume additivity, select an attraction basin or translate an expression marker to treatment efficacy.

**오식·해석 감사** 가장 큰 근이 실제 세포가 도달하는 안정 상태인지는 별도 문제다. 표지자 변화만으로 임상 효과를 판정할 수 없다.

**형식증명 (Lean 4)** 결합체 정상상태 소거, 표적의 감소성, 연속함수 비교에 의한 가장 큰 근의 순서.

**수치·기호 검증 (SymPy)** 두 전사체의 정상상태와 매개변수 미분, 분모를 제거한 4차식.

**남은 필수 분기** 다중 안정 상태의 전이와 실제 병용 효과에 대한 저자 추측.
