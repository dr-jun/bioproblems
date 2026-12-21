# Track B 51 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 줄기세포에서 이중 히스톤 표지가 유지되는 조건 · modeling-dynamics-bivalent-histone-13062353

**완전 증명**  [원문](https://arxiv.org/abs/1306.2353) · Model Dynamics, Figures 4–6, Results 4.1–4.4 and Discussion

**등록 범위** Four-state synchronous finite lattice, phantom UU boundaries, periodic half replacement, zero or positive nucleation. Test whether any finite initial seed guarantees bivalent-domain establishment and characterize formation, loss, restoration and localization in this model.

유한 모형의 모든 시점 분포와 유일한 주기 정상분포를 구했다. 새 표지가 저절로 생기지 않으면 어떤 초기 개수도 장기 유지를 보장하지 못한다.

Write U,A,R,D for UU,AU,UR,AR. At site i in state vector x compute f using the stated phantom U padding and denominator 2l+1. At i=l=2 the left index is zero. The exact physical window condition is l+1≤i≤N−l. Put a=f_A r_UA+p_UA, d=f_R r_UR+p_UR, b=f_R r_AU+p_AU, c=f_A r_RU+p_RU with the appropriate local p. In the above order the rows are (1−2a−2d,2a,2d,0), (b,1−b−d,0,d), (c,0,1−c−a,a), (0,c,b,1−c−b). Use the article's small, stochastic rates and independent draws conditioned on x. Multiplying the selected row entries over all sites gives K(x,y), including simultaneous updates. Write 0 for all U and R for the product of independent replacement kernels when used as a matrix.

Start post-replication. At n cycles plus phase j, 0≤j<τ, the law is μPⁿKʲ, with pre-replication given by j=τ. This follows by conditioning once and then induction. For a specified pattern or any domain threshold take its indicator as last column multiplier. In particular use 1{x_i=D} for localization and their arithmetic mean for Fig. 5. For first formation or first loss, start by removing states already in the target, and multiply after each elementary transition by the diagonal indicator of the complement. The lost mass is exactly the cumulative hitting probability by partitioning paths by their first hit. This also covers arbitrary initial positions, time-dependent changes and different integer cycle lengths. These are finite expressions for probabilities, without simulating paths.

Every row of P gives at least ε to 0 by the event of replacing every site. For N≥1 remove this common mass and normalize by 1−ε to form the stochastic Q. The displayed positive series sums to one, is invariant by index shift and has truncation mass (1−ε)^k after k terms. Two laws contract in total variation by at least the factor bound 1−ε since the common term cancels and Q is stochastic. This proves uniqueness and convergence at each phase. If nucleation vanishes, 0 is absorbing and the chance of still having any mark after n divisions is at most (1−ε)^n. This bound does not predict rapid loss. Absence of one mark is itself irreversible when its independent source is zero. In particular with no sources a reset at the first division rules out even one D at the ten-cycle endpoint, for every initial seed. Loss before spreading is possible as well by removing marks one at a time without adding any when turnover and diagonal probabilities are positive.

Conversely at the formation rates either adjacent site can acquire A then D from a D neighbor while all others hold. From any one D, at most 2(N−1)=158 updates suffice for all D at N=80. All holds needed to remain there up to an observation and all retentions at finitely many replications have positive probability. All U cannot initiate this path without a source. With co-nucleation the same construction can start from U at that source, and repeated finite trials after reset imply eventual restoration with probability one at the stated positive rates. More generally the post-division stationary support consists exactly of states reachable from 0, by the series or invariance and the positive reset probability. Thus a local source can localize probability without imposing a hard spatial cutoff. Without either source the exact limiting profile vanishes at any finite cycle length. These results resolve the mathematical dynamics and qualify the deterministic reading of the threshold, without asserting that particular sample averages are population identities.

**오식·해석 감사** Fig. 5의 4개 이후 평탄화는 유한 모의실험 결과다. Discussion의 보장 표현을 확률 1로 해석하면 거짓이며, 왼쪽 무패딩 경계도 l+1이다.

**형식증명 (Lean 4)** 경계 반례와 올바른 구간, 전체 초기화 확률의 양수성, 매 회차 생존확률의 기하 상한을 증명했다.

**수치·기호 검증 (SymPy)** 국소 전이행렬의 합, 무표지 흡수 상태, 두 자리 복제와 경계식을 확인했다.

## 오가노이드의 표면 장력과 굽힘·가지 형성 · collective-cell-mechanics-small-organoid-191011919

**부분 해결**  [원문](https://arxiv.org/abs/1910.11919) · eq:energy1, eq:apicobasal_term, eq:redvol and eq:redvol_semianalytical

**등록 범위** Regular hexagon equilibrium at fixed volume, apical and basal asymmetry, geometric feasibility, 3D vertex morphologies and active neighbor exchanges.

세포 높이와 표면 장력 합으로 정해지는 축소 부피를 재유도하고 구형 한계를 구했다.

With unit cell volume and regular hexagon area 1/h the perimeter is √(8√3/h). Half the lateral area belongs to this cell. Write s=α+β>0. At h₀=2^(1/3)s^(2/3)/3^(1/6) the lateral term is twice s/h₀. For t=√(h/h₀) the excess in units s/h₀ equals (t−1)²(2t+1)/t², strictly positive except at one. With s=0 no positive minimizer exists. The area estimate N/h₀ gives v=2^(3/2)3^(3/4)√π Vs/N^(3/2). A closed surface needs v≤1 by the isoperimetric inequality. Above that bound the unstretched prism estimate cannot accommodate V. For principal curvatures c,d at height H expand the products of the offset length factors 1±cH/2 and 1±dH/2. The linear contribution flips with the tension difference and vanishes at equal tensions. This does not determine a unique global shape.

**오식·해석 감사** 중간면의 부피와 내강의 부피가 다르다. 평면 근사를 구형 한계 너머로 외삽할 수 없다.

**형식증명 (Lean 4)** 높이 비의 제곱근을 변수로 잡아 유일한 최솟값과 곡률 항의 분해를 증명했다.

**수치·기호 검증 (SymPy)** 평형 높이, 정규화 에너지 차이, 축소 부피 계수를 확인했다.

**남은 필수 분기** 곡면의 전체 꼭짓점 동역학과 이웃 교환이 만드는 분지의 상 경계.

## 줄기세포 사이의 밀어내는 힘과 거리 측정 · mechanically-driven-stem-cell-separation-231004272

**부분 해결**  [원문](https://arxiv.org/abs/2310.04272) · Stem cell interaction, Fig. TwoSCRDF and TwoSCbetaV0

**등록 범위** Periodic pair distances, annulus normalization, finite-range repulsion, daughter-mediated separation and tissue steady state.

거리 고리의 방향 오류를 고치고 주기적 정사각형의 모서리까지 적용되는 정규화와 반발 길이 역산식을 구했다.

For positive bin width the printed inequalities d≤r and d≥r+w are incompatible even at endpoints. Use a lower closed, upper open interval. With two independent uniform positions the minimum image displacement is uniform on the square of half-side b=L/2. Disk intersection area F(x) is zero for x≤0, πx² up to b, πx²−4[x² arccos(b/x)−b√(x²−b²)] through √2 b, and L² thereafter. The four excluded circular segments overlap only after the corner radius. Divide ordered counts by the displayed expectation for N≥2 and positive intersection area. At N=2,L=8,r=1,w=2 this expectation is π/4, while printed Ω=2. Zero area gives no estimator.

For equally spaced radii with spacing h the log values have form x−Aq^j where q=exp(−h/Lrep) and A>0. Recover q from the ratio of successive differences, then Lrep=−h/log q and A from the first difference divided by 1−q. A constant trace carries no length information. A nonzero plateau is a pair correlation, not a normalizable density on an infinite plane.

**오식·해석 감사** 원문의 두 계단함수는 양의 폭에서 동시에 켜지지 않는다. 인쇄된 Ω도 순서 있는 쌍의 균일 기대 개수가 아니다.

**형식증명 (Lean 4)** 인쇄된 두 부등식의 불가능성, 올바른 고리 구간, 세 거리에서의 역산을 증명했다.

**수치·기호 검증 (SymPy)** 수치 반례와 주기 경계의 면적·미분·감쇠율을 확인했다.

**남은 필수 분기** 자손 세포의 기계적 작용에서 반발 법칙과 조직 정상상태를 유도하는 단계.

## 골수 기질세포의 분열 시간과 자매세포 동기화 · lineage-topology-replication-kinetics-cell-250421818

**부분 해결**  [원문](https://arxiv.org/abs/2504.21818) · eqs tonga, cip, zumpa and dinamite, Branching process models and correlations

**등록 범위** Shifted exponential null, observed lineage topology, mean and fluctuations of colony sizes, sister correlations and interpretation of observed synchrony.

임계점에서도 유효한 세포 수 기댓값을 유도했다. 유한 관측의 동시 분열만으로 상관이 논리적으로 강제되지는 않는다.

For one newborn let F_k(t) be zero for t≤kτmin and otherwise 1−exp(−u)Σ_{j=0}^{k−1}u^j/j!, u=γ(t−kτmin). This is the CDF of k shifted exponentials by convolution or differentiation. A potential generation k−1 contributes in expectation (ma)^(k−1) cells born along independent ancestral paths before timing restrictions. Each next event has probability weight a and mean change m−1. Linearity or expanding the renewal transform gives the exact mean 1+(m−1)a Σ_{k≥1}(ma)^(k−1)F_k(t). Multiply by the initial count. For positive lag this is finite on each bounded interval, and the renewal equation uniquely propagates interval by interval. For zero lag the Poisson tails sum with factorial convergence. At ma=1 the coefficients are constant, giving 1+(1−a)γt at zero lag. At a=0 or m=1 the mean remains one. For ma<1 its limit is (1−a)/(1−ma).

For identical sister marginals expand the squared difference using covariance, with variance zero handled before forming a correlation. Correlating only sisters while retaining each single ancestral path law leaves the mean sum invariant. For any finite admissible tree with strictly positive fate weights, each open set of compatible event times strictly beyond the lag has positive independent-model probability by multiplying positive densities and censoring probabilities. Thus stepwise growth at finite time resolution is not by itself a logical contradiction. This support result cannot decide goodness of fit. The paper itself discusses generation dependence as an additional mechanism.

**오식·해석 감사** ma=1에서는 인쇄된 단순 극점 합의 분모가 0이 된다. 유한 시간 합은 이 경우에도 정의된다.

**형식증명 (Lean 4)** 갱신식의 변환, 특이점 반례와 임계 해의 항등식, 분산 관계를 증명했다.

**수치·기호 검증 (SymPy)** 지수분포 합의 분포함수 계수와 휴지기·사망이 포함된 변환을 점검했다.

**남은 필수 분기** 관측한 계보·분열 시간의 결합분포와 변동을 이용한 통계적 기각 여부.

## 종양 속 세포 이동 방향과 군집의 크기 · formation-motile-clusters-heterogeneou-240614196

**부분 해결**  [원문](https://arxiv.org/abs/2406.14196) · eq:angular_direction_both_pa_noise, eq:globalorderparameterP and eq:meanclustersize

**등록 범위** Finite-cell alignment with angular noise, order and cluster statistics, comparison of free and crowded motile populations and contact rearrangement.

방향이 독립 무작위일 때 유한 집단의 정렬도 제곱 평균은 1/N이다. 같은 정렬도에서도 군집 수는 다를 수 있다.

Condition on the contact graph and polarities. The deterministic resultant is nonzero whenever |γ| times degree is below one, by the triangle inequality. At equality a single opposed neighbor with γ=1 can cancel it and requires a tie rule. For defined headings independent Gaussian increments of variance 2Δt/τ multiply each off-diagonal complex product in expectation by exp(−2Δt/τ). The N diagonal terms remain one each. Expanding the norm gives the displayed identity. Independent uniform directions instead have zero off-diagonal expectation and exactly 1/N second moment, even though the expected vector vanishes. A pair of aligned cells may touch or be separated, yielding P=1 with S=2 or 1. Sampling a cell gives expected cluster size Σ S_i²/N, exceeding N/N_c by Σ(S_i−N/N_c)²/N. Equality requires all cluster sizes equal.

**오식·해석 감사** 정렬도가 무작위일 때 0이라는 본문 설명은 유한 표본의 등식으로는 성립하지 않는다.

**형식증명 (Lean 4)** 대각 성분을 보존한 잡음식, 무작위 방향의 반례와 보정값, 두 군집의 표본 차이를 증명했다.

**수치·기호 검증 (SymPy)** 두 방향의 적분과 일반 잡음식, 군집 가중치 차이를 확인했다.

**남은 필수 분기** 접촉 재배열과 혼잡도에 따른 군집 병합·분리의 정상분포.

## 유방암 두 약물의 상호작용과 투여 순서 · mathematical-modeling-identifies-optim-79764crc230257

**부분 해결**  [원문](https://doi.org/10.1158/2767-9764.crc-23-0257) · PMC10652811, Eqs 1–8 and dose scheduling section

**등록 범위** Original simultaneous interaction, reduced model with aPF=0, all phase subcompartments, WT-ER and Y537S comparison and schedule optimization.

양방향 유효 농도의 유일해, 일정 농도의 장기 성장 지수, 투여 순서를 바꿀 때 생기는 차이를 유도했다.

Scale concentrations by the positive half-response constants. Put A=1+aFP and B=1+aPF, both nonnegative. The x equation reduces to (1+pB)x²+[1+p−f(1+ApB)]x−f(1+Ap)=0. For f>0 the leading coefficient is positive and the constant is negative, so exactly one root is positive. Back-substitution gives a unique nonnegative y with no spurious denominator. If f=0 then x=0,y=p, and if p=0 then y=0,x=f. For the fitted B=1, y=p and x=f(1+Ap)/(1+p). At unit doses, unit Hill exponents and A=2 the product residual is 1/5 versus 1/4 at A=1. When λ>k and both exponents are positive, a larger A reduces the transition rate for positive doses. At equality of asymptotes the rate is constant, and reversal of their order reverses the comparison.

Index all phase compartments in order, including the modified last G1 rate, with doubling on return from the last G2M state. For positive rates the exponential mode balance (s+λᵢ)vᵢ=λᵢ₋₁vᵢ₋₁ with the factor two on return gives the displayed product. It increases from one to infinity on the positive line. The root has a positive eigenvector and all other roots have smaller real part by the absolute value bound on each factor. A zero rate breaks the cycle and gives spectral bound zero. In two dosing intervals changing a transition rate x to y the commutator at that compartment and its predecessor has entry (y−x) times the preceding rate when it is unchanged. Thus the mixed time coefficient in the ordered exponential generally changes. This alone cannot rank survival outcomes.

**오식·해석 감사** 양의 상호작용 계수가 길항이라는 설명은 감소형 전이율의 Bliss 잔여율 기준과 방향이 반대다.

**형식증명 (Lean 4)** 연립식의 이차식 소거와 비음수 해의 유일성, 상호작용 부호의 반례와 감소 방향을 증명했다.

**수치·기호 검증 (SymPy)** 단방향 환원과 부호, 순환 연쇄의 특수 행렬식과 순서 교환 차이를 확인했다.

**남은 필수 분기** WT-ER와 Y537S의 자료 기반 불확실성, 허용 일정 전체의 최적화와 실제 생존 결과.
