# Track B 19 · 종양 동역학과 세포 운명 결정

각 항목은 공개 질문과 원문 수식을 기준으로 검토했다. 수학 모형의 성질을 다루며, 치료 지침이나 환자별 효과에 대한 결론은 제시하지 않는다. 완전 반증은 명시한 보편 명제에만 적용한다.

## ProgenitorBindingSwitch · 골수 전구세포의 분화를 조절하는 신호

[mathematical-cytokine-induced-differen-fimmu201802048](https://doi.org/10.3389/fimmu.2018.02048) · 골수 전구세포의 분화를 조절하는 신호 · Eqs. (1)–(11), CSF stimulation and Figs. 5–8 · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=30279691) 인용 14회

**partial** · 세 자극에서 다섯 가지 안정 평형을 엄밀하게 가뒀다.

세 자극이 전구세포의 서로 다른 분화 반응을 만드는 과정에서 결합과 되먹임은 어떤 역할을 하는가? 결합 단백질의 양이 같아도 수용체 신호에 따라 분화 상태가 달라진다. 각 자극에서 한 안정 상태의 존재와 그 주변의 수렴을 확인했다.

**Scope fixed before proof**  Nonnegative ligand, free and total concentrations, positive time scales, slopes and binding coefficients. Resolve free-protein and ligand balances, zero endpoints, nonlinear gain and feedback. Retain full multivariable receptor and lineage responses to G-, M- and GM-CSF, not just the binding subsystem.

**Reconstruction.** Use [Supplement SM1–SM3, pp. 12–15](https://pmc-oa-opendata.s3.amazonaws.com/PMC6153365.1/Presentation_1.PDF). For a total T and inhibitor total I let x be free protein. Then T=M(x)=x+kIx/(1+kx), I_free=I/(1+kx). For T,I,k≥0 the map goes from 0 to infinity with secant slope at least one. At k=0 or I=0 we get x=T, and T=0 gives x=0. For k>0 use the positive radical branch in (9) including its zero endpoint. Implicit differentiation gives x_T=1/M′, x_I=−kx/((1+kx)M′). Binding reduces the direct positive feedback. The bound σw<4 alone would suffice for a fixed-inhibitor single self-loop. The paper uses larger gains and multiple loops.

Use the sigmoid from (1) and SM1. In XML (3) the exponent covers the whole denominator base, giving 1 at zero input instead of 1/2. The supplement resolves this rendering ambiguity. SM1 row 15 repeats the GM receptor basal symbol. SM2 puts −1 in the G receptor block and −1.2 in the GM block. We use the block-specific values and record their exact difference. This choice affects the computations.

**Eight-dimensional proof.** Write the vector field as ρᵢ(Fᵢ−xᵢ) in the order given in the certificate. The cube is strictly inward on every face. For each box the encoded center and radius integers are in units of 10⁻⁹. Replace the total coordinate by the free concentration evaluated at opposite corners of the inhibitor interval. Integer square root brackets the radical to 10⁻¹⁶. Bound each affine input by signed endpoints. For the exponential take the degree 41 sum at the absolute argument with a geometric upper tail starting at term 42, ratio bounded by |z|/43. Negative arguments use reciprocal bounds. Every image lies strictly inside its original coordinate interval. For row j the weighted derivative sum is at most σ Uⱼ(1−Lⱼ) times the absolute weighted input changes, using the implicit derivative bounds above. The script checks it is strictly less than the j-th radius for all 40 rows.

Thus each map is a contraction in the sup norm scaled by the radii. There is one fixed point per box. On a face attaining the maximal scaled distance to this point the upper right derivative of that distance is at most −min(ρᵢ)(1−q) times itself, with q the maximal row ratio. This proves local exponential attraction for the actual continuous-time network. With only G=1 the PU.1 and total C/EBP coordinates round to (.044,.999), with only M=1 to (.993,.081), and with only GM=.6,.9,1.2 respectively to (.957,.292), (.984,.864), (.054,.998). These distinguish the three expression profiles. Flow approximations served only to locate boxes. Existence inside a box alone gives no conclusion about arrival from SM3.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/ProgenitorBindingSwitch.lean)**  자유 단백질 양의 유일성, 질량 방정식, 수용체 보존, 시그모이드와 기저값 표기 차이, 수축 부등식.

**[수치·기호 검증 (SymPy)](../certificates/mathematical-cytokine-induced-differen-fimmu201802048/verify.py)**  8개 방정식에 대해 5개 상자의 모든 면에서 안쪽을 향하는 부호와 가중 도함수 상계를 유리수로 확인했다. 상자 안의 유일성과 안정성은 아래 논증을 사용한다.

**남은 필수 분기**  초기값 표에서 각 상자로 들어가는 경로와 경계, 자극 전 범위의 분기 수 및 두 자극을 섞었을 때의 계통 비율은 미확정이다.

## LeukemiaDoseFunctional · 백혈병에서 개인별 약물 농도 조절

[optimal-control-framework-automated-design-fbioe202000523](https://doi.org/10.3389/fbioe.2020.00523) · 백혈병에서 개인별 약물 농도 조절 · Eqs. (1)–(21), §§3.3–4, CT4TD scenarios (i) and (ii) · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=32548108) 인용 14회

**partial** · 경구 투여 직후 양의 농도 하한은 불가능하며, 투여 시각을 정규화하는 부호도 반대다.

개인별 약물 모형에서 목표 농도 유지와 종양 부담 감소를 어떻게 최적화하며 하한 농도는 실제 보장되는가? 진단 직후와 약물 농도가 이미 유지되는 시기를 구분했다. 고정된 투여 시각의 종양 부담 목적함수에 대해 전역 최적성 조건을 얻었다.

**Scope fixed before proof**  Oral positive PK rates, nonnegative finite doses, zero initial concentration. Test both target objectives including the asserted lower bound and leukemia log-rate versus exposure trade-off. Account for repeated rates, equality, step loss, fixed and variable schedules, the control-to-dose mapping and the personalized clinical-data comparison.

**Oral exposure.** Set r=CL/V and k=k_a. Each dose at s contributes zero before s and fDk/V times (exp(−rh)−exp(−kh))/(k−r) at h=t−s≥0. The equal-rate factor is h exp(−rh). This is continuous at every dose. The sentence following (5) equating gut amount divided by V to C contradicts (2) at time zero with unit dose, bioavailability and volume. Use blood amount instead. For a positive target at initiation continuity gives a nontrivial deficit interval, including any finite number of simultaneous initial doses. The finite step loss (15) is not a hard constraint. Under a preloaded or delayed observation window, the minimum on each dose-free interval is attained at an endpoint: the derivative of the two-exponential response has at most one zero, a maximum if interior, by C″=−k²χg/V at a stationary point. The identically zero case is immediate. Hence endpoint tests give the precise non-strict feasibility test in this setting, including equality. A strict minimum target uses strict endpoint inequalities on closed windows.

**Corrections.** For initial a,b in (6) the second compartment equals b exp(τt)+γa(exp(λt)−exp(τt))/(λ−τ). At equal rates use (b+γat)exp(τt). The negative exponent in (8) gives derivative 3 instead of 1 for a=γ=1,b=0,λ=−1,τ=−2. The residual formula holds for all admissible nonzero λ with γa≠0. After (19) one must maximize the negative of the loss to implement minimization. Equation (21) specifies real bin integrals, which can equal 1/2. Integer rounding needs an additional rule. In [supplement §1, S1–S2](https://pmc-oa-opendata.s3.amazonaws.com/PMC7270334.1/Data_Sheet_1.pdf) the printed factor t₀−t_f gives endpoint 2t₀−t_f. Use t_f−t₀ with nonnegative pulse of positive integral. The cumulative normalized bin integrals then give every ordered schedule, including ties, by choosing constant densities on bins.

**Optimization.** For fixed times C is a nonnegative linear combination of dose kernels. For n=1 in the Hill law (17) has variable part W C−A C/(k₅₀+C), where A=W₁ K Emax/log(10), W=W₂. For A>0 the exact tangent remainder in the proof is strictly positive off contact. Thus on a compact convex dose box the optimum is precisely where the integrated derivative against every feasible kernel variation is nonnegative. The exposure is unique. Distinct times before the endpoint yield unique doses by successively restricting to the first interval where coefficients differ. A=0 gives a linear problem. For (14) replace the derivative by a measurable sign of C−target in [−1,1] at contact, using the subgradient of the integral of an absolute value. For the step cost with G≥0, the value is lower semicontinuous, continuous except at contact. A positive constant target has only finitely many contacts for each finite schedule since each analytic piece decays to zero on extension and cannot be identically equal to it. Dominated convergence gives continuity of the integral on the compact schedule and dose set. Dense finite meshes therefore converge to the minima of all three costs. Neither a finite Fourier search nor maximizing positive loss proves the exact minimum.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/LeukemiaDoseFunctional.lean)**  농도가 하한을 밑도는 양의 시간 구간, 식 (8)의 반례와 두 지수 경우의 보정, 시간 정규화, 약효 비용의 접선 부등식.

**[수치·기호 검증 (SymPy)](../certificates/optimal-control-framework-automated-design-fbioe202000523/verify.py)**  흡수율과 제거율이 같을 때와 다를 때의 해, 인쇄된 해의 초기 도함수 결함, 노출 비용과 시간 정규화의 기호 검산.

**남은 필수 분기**  22명의 자료별 비교, 실제 정수 변환 규칙과 최적화 프로그램의 구현 결과는 재현하지 못했다. 초기 구간 반례는 정상상태의 농도까지 배제하지 않는다.

## StatSurvivalSwitch · 암세포의 신호 전달과 사멸

[mathematical-stat-signalling-pathways-cancer-1098rsos210594](https://doi.org/10.1098/rsos.210594) · 암세포의 신호 전달과 사멸 · Eqs. (2.9)–(2.16), Table 1 and Figs. 3–5 · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=34631119) 인용 11회

**verified** · 고정된 신호에서 두 안정 상태와 그 경계를 분류하고 종양 크기의 해를 구했다.

같은 신호에서 암세포 사멸과 생존 상태가 모두 안정할 수 있는가? 각 상태는 종양 성장에 어떻게 연결되는가? 논문이 제시한 수치적 쌍안정성을 해석적으로 재검증했다. 신호가 조금만 있어도 항상 한 상태뿐이라는 그림 설명은 틀리며, 실제 그림의 J=1 조건에서는 결론이 성립한다.

**Scope fixed before proof**  Classify the intracellular bistability mechanism for nonnegative fixed signals including folds, any nonnegative intracellular start, strict B and X thresholds and induced tumor growth in (2.13). Keep both STAT source coefficients as in (2.9)–(2.10). Include the tumor response formula for varying inputs. Distinguish the mechanistic question from optimization of therapy in later sections.

**Fixed inputs.** Take x=S₁, y=S₃, a=λS₁ S and b=(1+4J)/(5+λS₂ S), using the subscripts in (2.9–10). Both coefficients equal one on substitution of Table S1 and S*=.01 μg/mL, S₁*=2.43, μ=.0289. We retain general a,b≥0 in the elimination. Use the dimensionless model as specified in Table 1. In (2.8) B in F₄ requires the scale B* squared, whereas X* squared would rescale a different inhibitor. The derivative of a square is strictly positive only away from zero. For reproduction see [supplement, equations 10–20 and Table S1](https://doi.org/10.6084/m9.figshare.16656951).

Set F(y)=8/(2+3y²), G(x)=4/(1+x²). The vector field is (a+F−x,b+G−y). Every real root of P=(x−a)[2(1+x²)²+3(b(1+x²)+4)²]−8(1+x²)² gives exactly one equilibrium, with a<x≤a+4, y=b+G(x), B=b+1/6+29/[6(1+x²)], X=(1/5+4/(1+B²))/5. Conversely substitution gives P=0. The strict death gate is exactly B<36/25. The strict survival region requires B>√(27/13). The gap and both endpoints belong to neither strict region. The death indicator vanishes there. The middle state for S=.4,J=0 has 1.407<B<1.408 and .308<X<.309. The supplement after (17) gives .2084 for X. Rounding cannot bridge this gap.

**All branches and their stability.** Write H(x)=a+F(b+G(x)). The linear eigenvalues are −1±√H′ and −6/5,−5. For x>0 each of F,G has Schwarzian derivative −3/(2x²), obtained by differentiating their form as a fractional linear function of the square. By composition the Schwarzian of H is strictly negative. Thus (H′)^(-1/2) is strictly convex with positive second derivative, tending to infinity at both ends. Hence H′=1 has at most two roots counted with multiplicity. Rolle gives at most three fixed points counted with multiplicity. The sign of x−H goes from negative to positive. A simple upward crossing is attracting, a downward one a saddle.

To include nonhyperbolic cases, take V with gradient (−G′(x)(x−a−F(y)),−F′(y)(y−b−G(x))). Cross derivatives coincide. Its derivative along the flow is G′ x′²+F′ y′². Nonnegative solutions enter the positive quadrant immediately and eventually stay in a compact interior rectangle by the production bounds and positive lower bounds there. Every limit point is stationary by strict decrease and invariance. The limit set is connected, hence a single root. For each x the minimum of V in y occurs at b+G(x). The reduced derivative is −G′(x)(x−H(x)). This proves stability and attraction at an upward triple root too. A double root is unstable from its downhill side. On the other side start on y=b+G(x) close to the root, with x′ directed toward it. The vector field is cooperative in (x,−y), so order and the sign of the velocity in the corresponding quadrant are preserved by the variational equation. The trajectory is trapped by the equilibrium and converges to it. The same order interval argument traps points between the start and the root. These rules include a possible cusp and all initial values. The downstream stable linear filters converge by variation of constants.

**Quantitative check.** At J=0 clear (5+S)² and take the discriminant of the quintic in x. There are precisely two simple zeros on [0,1], one in (.304,.305), the other in (.530,.531). At S=0,.4,1 the real-root counts are 1,3,1. The leading coefficient stays positive, and every real root is admissible. Hence these are simple folds with two distinct states at each endpoint. Throughout this range H′(3/2) and H′(11/5) exceed 1: the factors |F′(b+G)| are smallest at b=1/5 since their arguments exceed √2/3. Consequently the left attracting branch lies below 3/2 and the right one above 11/5, giving strict survival and death respectively by the B formula. The same inequalities locate the corresponding double roots on the two sides. The single branches outside the folds continue the remaining attracting branch. For J=1 the map is pointwise bounded above by that for S=1 which has its only root below 1.59. Every equilibrium therefore has x<1.59, y≥5/6+4/(1+1.59²)>1.3, B>√(27/13). This establishes the signal-independent fate on the actual slice of Fig. 5. The broader caption for all J>0 fails already at J=.01, S=.4, with disjoint simple root brackets and opposite outer fates.

**Tumour response and boundary trajectories.** Even for time-varying signals let I be the strict death indicator, g=.12(1−Ix²/(100+x²)), A=g−.1I and N=T(0) exp(∫₀ᵗ A). Then T=N/(1+∫₀ᵗ gN/100), including T(0)=0. Differentiation almost everywhere gives (2.13) and the denominator is positive. For (2.14–16) solve S,D by exponential convolution and J by integrating factor exp(∫(1.3+D)). The intracellular variables are uniquely determined by smooth right-hand sides with bounded production on finite intervals for locally integrable nonnegative inputs. This also gives a well-defined measurable gate at every threshold crossing.

For fixed signals the gate eventually settles. The only nontrivial case is B∞=36/25, where X∞>.3. Deviations u=x−x∞, v=y−y∞ solve u′=−u−p(t)v, v′=−v−q(t)u with positive secant magnitudes tending to p₀,q₀. Opposite-sign quadrants are invariant and give a fixed sign of the B forcing deviation −q(t)u/4+6v/5. If both deviations retain the same sign, R=u/v>0 solves R′=qR²−p and tends to √(p₀/q₀): outside any fixed neighborhood at late times the upper side forces finite-time blowup and the lower side forces a zero, both impossible. Thus qR tends to √(p₀q₀)<4.8 since each slope has maximum below 4. The forcing again has eventual fixed sign. Identically zero deviations give homogeneous decay. After multiplying by exp(6t/5), the B deviation is eventually monotone and can change sign at most once more. This proves the claim even for approaches along the stable direction, without assigning a strict sign from equality.

For positive initial tumour size the eventual off state gives limit 100. In the on state, comparison with constant logistic coefficients arbitrarily close to their limits gives limit 100 max(0,(20−x∞²)/120), including equality by squeezing. At x=4.5 the formal fraction is −1/480, so the physical limit is zero, in contrast to the positive estimate in the supplementary parameter discussion. Optimization of later treatment protocols is a separate question from the registered signalling mechanism.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/StatSurvivalSwitch.lean)**  평형 다항식의 양방향 환원, 에너지 감소 부호, 사멸 문턱, 낮은 양의 J 반례의 부호, 중간 평형 및 단위 보정, 종양 해의 몫 미분 항등식.

**[수치·기호 검증 (SymPy)](../certificates/mathematical-stat-signalling-pathways-cancer-1098rsos210594/verify.py)**  스튀름 근 개수와 판별식, 두 분기점의 유리 구간, 세 대표 자극과 J=1 및 J=0.01, 에너지 미분, 안장점 수치와 성장률을 검사했다. 수렴과 매개변수 전 구간 논증은 아래에 있다.

## DietResistanceCostate · 식이에 따른 유방암 내분비 치료와 내성

[mouse-experiments-suggests-that-optimal-230110553](https://arxiv.org/abs/2301.10553) · 식이에 따른 유방암 내분비 치료와 내성 · Model3, ocp, thm6, thm7 (adjoint1–2, optimalitycond), Simulation results · [OpenAlex](https://openalex.org/W4392916239) 인용 8회

**partial** · 내성 세포로 전환되는 항의 부호를 고치고 최적제어의 존재를 증명했다.

식이군별 약물 내성과 치료 반응 차이를 최적제어식으로 검증할 수 있는가? 식이군에 따라 정해지는 양수 매개변수를 그대로 허용했다. 인쇄된 수반방정식은 상태식에서 유도되는 식과 일치하지 않는다.

**Scope fixed before proof**  Positive calibrated parameters for both mouse diet groups, nonnegative initial states, integer Hill exponent and bounded measurable aromatase inhibition as in the source. Verify optimal existence, necessary conditions, the implemented diet comparisons and timing conclusions separately.

**Existence.** On the paper's finite treatment interval with prescribed entry data and controls in [0,.99], put g=k₁E/(a₁+E), b=ca₂ˡ/(a₂ˡ+Eˡ), d=ca₃ˡ/(a₃ˡ+Eˡ). The four faces are inward or tangent. Addition gives (S+R)′=(gS+k₃R)(1−m₁(S+ηR))−bS. Thus for η>0 total mass is bounded by the larger of its initial value and 1/(m₁ min(1,η)). For η=0 use an exponential upper bound on finite intervals. F is bounded by its logistic envelope and E by the linear input bound. The solution is unique by local Lipschitz continuity. In a minimizing sequence take a weak L² subsequence of controls and uniformly converging states by equicontinuity. The box is weakly closed. In the integral equations the only product uF passes to the limit by uniform convergence of F and weak convergence against indicators times F. The quadratic cost is weakly lower semicontinuous. This proves existence for both diets. Strict convexity in u with states frozen alone gives no global uniqueness.

**Correction to thm7.** With running weights w and costate p, use p′=−(wS,wR,0,0)ᵀ−Dfᵀp, p(T)=0, where wS and wR denote weights. Differentiating k₃R(1−m₁(S+ηR))+dS makes its contribution to p₁′ equal to p₂(m₁k₃R−d). The displayed plus d differs by 2dp₂. Since p₂(T−h)=wR h+o(h), the discrepancy occurs on actual terminal arcs with positive weights, even when R starts at zero. Vary u toward any admissible control and integrate the linearized equation against p. The resulting variational inequality gives u=clip(rFp₃/wu,0,.99), as in the article with the corrected adjoint. For equal tumour weights, S,F>0 and S+ηR<1/m₁ at the endpoint, the leading term of p₃(T−h) is h² wS S[g′(1−m₁(S+ηR))−b′]/2>0. The correct p₁ minus the printed one has leading difference d wR h² and p₂ differs only at order h³. Hence the p₃ difference has leading term (∂E f₁)d wR h³/3>0. Projection is interior for small positive h in this case. Thus even the terminal controls cannot generally coincide. This diagnostic does not assume which equation was used in software.

**Timing.** Positive S stays positive on finite intervals by the exponential solution. Nonzero total tumour cannot vanish in finite time. This leaves any reported numerical threshold comparison separate. In Simulation results the printed detection test is strictly below 500 for m₁=1/2000. For a scalar diagnostic 499+t that test holds at zero, while first reaching 500 occurs at one. If upward detection is intended use the first time at or above 500, with infinity for no crossing. The example concerns the predicate only.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/DietResistanceCostate.lean)**  민감 세포 변화에 대한 내성 방정식의 정확한 변분, 부호 반례, 총량 항등식, 제어 투영 부등식과 검출 시점 비교.

**[수치·기호 검증 (SymPy)](../certificates/mouse-experiments-suggests-that-optimal-230110553/verify.py)**  전환항의 편미분, 질량 보존, 말기 전개에 필요한 적분, 검출 문턱을 확인했다.

**남은 필수 분기**  교정식을 사용했을 때 두 식이군의 치료 종료 순서와 시나리오별 수치 비교가 유지되는지 확인이 필요하다.

## MultipointTumourClosure · 여러 시점의 관측값으로 출발하는 종양 모형

[local-global-dynamics-cancer-tumor-190210203](https://arxiv.org/abs/1902.10203) · 여러 시점의 관측값으로 출발하는 종양 모형 · (1.1)–(1.5), (2.1), Theorems 2.1–2.2, Condition 3.1, Theorem 3.1 and §§4–7 · [OpenAlex](https://openalex.org/W2937038057) 인용 1회

**disproved** · 다중 시점 자료의 유일성과 모든 궤적이 평형으로 수렴한다는 일반 명제에 각각 반례가 있다.

여러 시점의 관측으로 초기치를 정할 때 해와 흡인 영역은 유일하게 결정되며 비음성, 유계성, 안정성이 보장되는가? 같은 자료가 서로 다른 양의 정지 해를 허용한다. 별도의 양의 매개변수 족에서는 호프 분기로 주기해가 발생한다.

**Scope fixed before proof**  Test multipoint well-posedness for the actual allowed real coefficients and nonnegative resulting initial state and the general Banach-space claims. Preserve dissipativity, boundedness, invariance, local/global stability and basins, distinguishing inconsistent assumptions from nonvacuous counterexamples. Retain later theorems with different assumptions.

**Uniqueness fails for the stated data.** In (2.1) take the scalar constant field 1 with t₀=0, t₁=1, T=3, δ=3/2, r=2 and coefficient a=1. The field is bounded by 1 and globally Lipschitz, including on any ball used in Theorems 2.1 and 2.2. Every solution is z+t. For base datum b the condition is (1−a)z=b+a. Taking b=−1 allows both z=1 and z=2, in fact every z. Taking b=0 allows none. The fixed-point proof treats the unknown center as supplied. With displacement h the exact repair is z=(b+ah)/(1−a) off resonance, and b+ah=0 is the compatibility condition at resonance. For a globally L-Lipschitz field a sufficient repair is Σ |aⱼ|exp(L(tⱼ−t₀))<1 by contraction of z↦b+Σ aⱼ Φ(tⱼ,z).

**Within (1.1)–(1.4).** Take the three rates x(4−x−y−z), y(1−y−x/4), z(6x/(1+x)−x−2). They use logistic growth, losses with the indicated partners, r₁>r₂ and positive coefficients. Both (1,3/4,9/4) and (2,1/2,3/2) are strictly positive stationary solutions with zero base data and one common future observation of weight one. This meets (1.4) at any positive delay. Hence the same data cannot specify a single limiting equilibrium or a single-valued basin assignment. In the specialization preceding (1.5), h₁(x,z) requires xz rather than xy and the interaction in the second component must be subtracted to specialize (1.1). The two discrepancies are a x(y−z) and 2a xy. Likewise the bound defining Kᵢ below (3.1) uses x₁ in every observation, which fails to bound the other coordinates without a comparison assumption. Use xᵢ for the corresponding initial value. This repairs only the initial estimate.

**Independent counterexample to convergence.** For the general model (1.1), with the loss signs as stated there, take
```
x′=x(4+θ−x−(2+θ)y−z)
y′=y(2−y−x)
z′=z(12x/(1+x)−x−5).
```
For |θ|<1 all parameters are positive, the first two carrying capacities are 4+θ and 2, and r₁>r₂. The equilibrium (1,1,1) has characteristic polynomial (s+2)(s²+1)−θs. At zero the isolated pair ±i has crossing derivative 1/5−i/10 for the positive frequency. Write A for the Jacobian and B,C for the second and third derivatives without factorials. With q=(1,(−1+i)/2,−2i)ᵀ and row p=((3+i)/10,(−2+i)/5,(−1+3i)/10), Aq=iq, pA=ip and pq=1. With v the conjugate of q, the certificate evaluates

G₂₁=p[C(q,q,v)−2B(q,A⁻¹B(q,v))+B(v,(2iI−A)⁻¹B(q,q))]=−17/10−119i/60.

Thus the first Lyapunov coefficient is −17/20. The smooth local Hopf theorem gives nonconstant periodic solutions for sufficiently small positive θ, staying strictly positive by proximity to (1,1,1). They satisfy the local-data case with all observation coefficients zero. For nonzero coefficients just take one observation at any sufficiently small positive time, coefficient 1/2 in each component and base datum equal to the starting vector minus half the observed vector. This is positive and meets (1.4). A periodic orbit is bounded but fails to converge, refuting the unqualified joint assertion at the end of §1.

**Scope of the refutation.** The logistic loss specialization itself preserves the nonnegative octant by its multiplicative form. For general positive coefficients x,y have logistic upper bounds. With κ=a₁₃k₃/r₃, W=x+κz satisfies W′+d₃W≤(r₁+d₃)x−(r₁/k₁)x², yielding an absorbing bound. This does not imply convergence. In Condition 3.1, (1) gives B₂′(0)>D₂′(0), while (6) gives B₂′<D₂′−∂₂h₂≤D₂′ arbitrarily near zero, impossible by continuity. Equivalently integrate the strict derivative inequality up to a small positive argument and take the one-sided derivative at zero. The periodic example addresses §1 under (1.1)–(1.4) only. It does not purport to satisfy that inconsistent condition or to disprove separate sufficient conditions in §§4–7. Those conditions cannot rescue the two universal assertions above.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/MultipointTumourClosure.lean)**  다중 시점 조건의 해 분류, 아핀 경로의 미분, 같은 자료의 두 양의 종양 평형, 부호·인수 보정, 분기 다항식과 횡단 기울기의 대수식.

**[수치·기호 검증 (SymPy)](../certificates/local-global-dynamics-cancer-tumor-190210203/verify.py)**  야코비안 행렬식과 단순근의 이동, 좌우 고유벡터 정규화, 2·3차 미분으로 첫 리아푸노프 계수를 계산했다. 주기해 존재는 아래 호프 정리 적용에 의존한다.

반증 대상은 제1절의 보편 수렴 주장과 정리 2.1·2.2의 유일성이다. 뒤 절의 서로 다른 추가 가정에 따른 개별 충분조건의 진위는 별개다.

## RadiationRecoveryRatio · 암세포와 정상세포 경쟁에서 방사선 치료

[competitive-tumor-growth-optimal-radiotherapy-260303901](https://arxiv.org/abs/2603.03901) · 암세포와 정상세포 경쟁에서 방사선 치료 · controlled_system, cost_functional, cond_control, OCP, fig:model_control and Conclusions · [OpenAlex](https://openalex.org/W7133923364) 인용 0회

**disproved** · 최적제어만 정상세포를 완전히 회복시킨다는 주장은 성립하지 않는다.

방사선 모형에서 일정한 제어와 시간별 최적제어 중 정상세포를 회복시키면서 종양을 없앨 수 있는 것은 무엇인가? 유한 시간의 정확한 소멸은 불가능하다. 논문 수치에서 모든 유한 구간에 걸쳐 최적이 아닌 하나의 제어도 장기적으로 완전 회복에 이른다.

**Scope fixed before proof**  Positive H,C,r_H,r_C,K,gamma. Compare all measurable 0≤u≤umax≤1 with constant controls for 0≤lambda<mu≤1. Test the reported finite-time complete elimination, near-recovery, asymptotic exclusivity of optimized control, finite-horizon cost and the numerical parameter regime. Distinguish exact and approximate extinction.

**Finite horizons.** Put h=H/K, c=C/K, r=r_H, k=r_C/r, g=γK and d=μ−kλ. Both populations remain positive for finite time as their initial values times exponentials of bounded integrated per-capita rates. Each is bounded above by the larger of its initial value and one. Hence the literal finite-time elimination in the OCP caption is impossible from positive C, independently of controls. Small plotted values can represent approximate elimination. No particular numerical tolerance is asserted here.

**Constant comparison.** The cancer-free equilibrium is (1−λu/r,0) if viable. Its eigenvalues are λu−r and −du. The cancer-only branch is (0,1−μu/(kr)), with invasion eigenvalue [du−kg(1−μu/(kr))]/k. The interior determinant is −krghc. The strict sink tests need u>0 on the healthy branch, and the λ=0 case must not divide by λ. At u=0 the zero eigenvalue gives no attraction from an interior point because hᵏ/c cannot increase. At either axial viability equality the corresponding scalar equation has quadratic decay. For λ>0 and u>0 the target (1,0) is not stationary. At λ=0, even a positive constant can recover (1,0) as shown below.

**All measurable inputs.** Put Z=hᵏ/c. Then Z′=duZ−kghᵏ. For U=∫₀ᵗ u,
Z=exp(dU)[Z(0)−kg∫₀ᵗ exp(−dU(s)) h(s)ᵏ ds].
This identity holds also at d=0. If d≤0 or total exposure is finite, Z stays bounded above, ruling out the joint limit. More generally full recovery is equivalent to Z→∞ and, when λ>0, ∫ₜᵗ⁺¹u→0. Necessity follows from the log h equation. Sufficiency follows since c≤max(1,h₀)ᵏ/Z→0. For v=1/h, v′=−[r−(r+g)c−λu]v+r. Over every late unit interval the perturbation has uniformly vanishing integral. The homogeneous factor over each such interval tends to exp(−r) and the integrated forcing tends to 1−exp(−r) uniformly by the integrating factor formula. Iteration gives v→1 at integers and the same formula gives convergence in between. For constant λ=0 with other table values, u=.5 and initial (.9,.1), Z′≥μuZ−kg forces divergence. This handles that endpoint.

**Counterexample with positive toxicity.** Use the source values h₀=.9,c₀=.1,r=3,k=1/5,g=.0385,λ=.025,μ=.189 and admissible bound .7. Then h≤1, Z₀>1, d=.184. The constant .7 yields Z→∞ by Z′≥.1288 Z−.0077, giving h→1193/1200 by scalar comparison. Now take the explicit mathematical input u(t)=12/(20+t). It lies in [0,.6]. The bracket in the exact Z formula is bounded below by Z₀−20kg/(12d−1)>0. Hence c=O((1+t/20)^(−12d)) and h→1. On every finite horizon T>0 this input is strictly suboptimal. Replacing it by zero on the last ε units saves at least εu(T)² in effort. Bounded vector fields and Lipschitz state penalty on the compact box imply at most Mε² change in integrated state penalty, strictly smaller for small enough ε. This directly refutes exclusivity in the Conclusions without assuming anything about a solver. A finite course followed by zero input cannot have that limit.

**Cost comparison with all controls.** A minimum exists by weak L² compactness of the admissible box, equicontinuity of the trajectories, passage to the weak limit in control-affine terms and lower semicontinuity of effort. For an explicit global value construction take n equal cells of width Δ=T/n and levels j u_max/n. Minimize the original cost by finite enumeration with exact flows. For any measurable control round each cell mean down to the nearest level. Effort cannot increase by Jensen. Write the field as f₀+u f₁. If M bounds speed, L the state Lipschitz constant, B bounds |f₁|, D bounds |Df₁| and P the state penalty Lipschitz constant on the box, the change of trajectory is bounded by
exp(LT) [(B+TDM) u_max Δ + BT u_max/n].
Indeed the primitive error from averaging vanishes at cell edges and is at most u_max Δ elsewhere. Integrate by parts along the original trajectory, then add rounding error and apply Gronwall. The grid minimum minus PT times this bound is a lower bound for the true value, with the grid minimum an upper bound. The same construction restricted to constants uses only the rounding term. Thus one can enclose both values and their difference to arbitrary precision. The varying minimum is no larger, and is strictly smaller whenever a positive constant attains the best constant cost by the terminal saving argument. At u_max=0 the classes coincide. This cost analysis entails no claim of reproducing the plotted numerical trajectory or its accumulated dose.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/RadiationRecoveryRatio.lean)**  양수 보존식, 비율 미분의 대수 환원, 감쇠 제어의 허용 범위와 하한, 말기 비용 절감, 독성이 없는 경계와 침입률 식을 확인했다.

**[수치·기호 검증 (SymPy)](../certificates/competitive-tumor-growth-optimal-radiotherapy-260303901/verify.py)**  평형식·행렬식·침입률과 원문 계수의 정확한 분수를 검산했다. 시간 적분, 극한과 최적화 논증은 별도다.

논문 결론의 배타적 주장을 반증했다. 수치 그림에서 정한 허용 오차 내의 회복이나 임상 효과를 반박한 결과는 아니다.
