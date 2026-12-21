# BioProblems Track B 60 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## BTK 표적 점유율로 염증 변화량을 결정하는 조건 · [quantitative-mechanistic-pk-pd-1039c6sc03306g](https://bioproblems.org/api/problems/quantitative-mechanistic-pk-pd-1039c6sc03306g)

**부분 해결** · [원문](https://doi.org/10.1039/c6sc03306g) · PMC5417014, Eqs. 1–4, Modeling target occupancy and efficacy · 인용 32

**등록 수리 명제**  Previously we described a mechanistic pharmacokinetic-pharmacodynamic (PK/PD) model that used drug-target binding kinetics to successfully predict the in vivo efficacy of antibacterial compounds in models of Pseudomonas aeruginosa and Staphylococcus aureus infection.

**등록 질문**  Correlating target engagement with in vivo drug activity remains a central challenge in efforts to improve the efficiency of drug discovery.

**고정한 식**  Y=AD−AD₀, Y′=[k_inf h/(h+x)−k_out(t)]Y, x=TO(t)^n, h=TO₅₀^n | TO=1−exp(−k₅It/(Kᵢᵃᵖᵖ+I))

BTK 점유율이 시간에 따라 변할 때 염증 지표를 결정하는 누적량과 증가·감소가 갈리는 조건을 구했다.

**형식증명 (Lean 4)**  지수형 해의 미분과 순서의 필요충분조건, 감소를 결정하는 점유율의 경계를 증명했다. [명제](../lean/BioProblems/Statements/BtkActivityIntegral.lean) · [증명](../lean/BioProblems/Proofs/BtkActivityIntegral.lean)

**수치·기호 검증 (SymPy)**  한 구간의 해, 점유율 의존성, 반전점과 비가역 결합식을 미분해 검산했다. [검증 코드](../certificates/quantitative-mechanistic-pk-pd-1039c6sc03306g/verify.py) · [인증서](../certificates/quantitative-mechanistic-pk-pd-1039c6sc03306g/certificate.json)

**별도 수학 논증**

원문의 관절염 모형에서 점유율 TO와 TO₅₀를 같은 단위로 두고 Y를 기저치에서 뺀 발목 지름이라 하자. k_inf=K≥0, k_out=D(t)≥0, n>0, h>0로 둔다. 유계 측정가능한 점유율과 국소 적분가능한 D에 대해 G(t)=∫₀ᵗ[Kh/(h+x(u))−D(u)]du라 놓으면 Y=Y(0)exp G이다. 적분인자를 곱하면 도함수가 거의 어디서나 0이라 유일하다. Y(0)=0은 영원히 0이고 음수이면 크기에 대해 같은 식이 적용된다.

양의 Y에서 D=0이면 감소하지 않는다. D>0이면 x>h(K/D−1)일 때만 감소하고 같으면 순간적으로 정지한다. K<D이면 항상 감소하고 K=D이면 x=0에서만 정지한다. 두 궤적이 같은 초기값과 D,K,h를 공유할 때 최종 지름의 순서는 G의 순서다. K>0이면 점유율이 거의 어디서나 더 크고 양의 측도에서 엄격히 크면 최종 초과 지름은 더 작다. 같은 평균 점유율은 같은 결과를 보장하지 않는다. 예를 들어 TO₅₀=1/2, n=2에서 TO=1/2 상수와 0 및 1을 절반씩 쓴 경우 잔여 활성의 평균은 각각 1/2와 3/5다.

**오식 감사**  본문 Eq. 3과 시간 의존 소실을 포함하는 Eq. 4를 분리했다. 기준 지름 AD₀와 관측 시작 지름의 차이가 0이면 자발적 증가가 없다는 모형 경계를 명시했다.

**문제 분해 (로드맵)**  이 연구의 BTK 모형에서 점유율이 주어졌을 때의 식이다. 개체별 혈중 농도로부터 점유율과 실제 약효를 동시에 식별하는 일반 문제는 남는다.

원문 파일 SHA-256  `8b3d228db0a2b3f85b14ce83d42539e4df9f4bcfc7d353e02115cb66ffb3fb89`

## 치료 중 암 진행 시간을 예측하는 확률모형의 유효 범위 · [mathematical-modeling-therapy-induced-01038srep22498](https://bioproblems.org/api/problems/mathematical-modeling-therapy-induced-01038srep22498)

**부분 해결** · [원문](https://doi.org/10.1038/srep22498) · PMC4772546, Eqs. 1–5, 10–12 and 15, initial data, Supplementary Table S1 · 인용 89 · RCR 2.9 (기등록)

**등록 수리 명제**  For the Sun–Bao–Shao (2016) targeted-therapy cancer drug-resistance model (Methods Eqs. 1–16): (1) prove in the deterministic primary-tumor core (Eqs. 1–2) that for any positive mutation rate u > 0 no coexistence equilibrium with C_S > 0, C_R ≥ 0 exists, so the resistant-takeover state (0, T_max) is the unique nontrivial nonnegative equilibrium with unconditionally stable lower-triangular Jacobian eigenvalues -(u + d̃_S) < 0 and -r̃_R < 0, and prove that the angiogenic ODE (Eq. 4) admits the unique positive steady state C_K*(y) = r̃_K K_max y / (r̃_K y + d_K K_max) ∈ (0, K_max) (y = (C_S + C_R)^{1/3}) strictly increasing in y and driving the saturating carrying capacity T_max(C_K) = C_K / (1 + C_K / K_Tm) ∈ (0, K_Tm); (2) prove the exact analytic HasDerivAt solution and exponential Filter.Tendsto convergence of the DIRF ODE (Eq. 6) to the quasi-steady state [DIRF]* = (V_DS / d_DIRF)(D / (K_DS + D)) C_S (Eq. 7), plus tight bounds and strict monotonicity of DIRF-modulated growth, dissemination, and metastasis rates (Eqs. 8–11); (3) prove mechanistically why BRAFi+MEKi (Eqs. 13–14) raises both sensitive killing d̃_S and resistance-promoting [DIRF], whereas BRAFi+PI3Ki (Eq. 15) strictly suppresses [DIRF]_Eff and lowers r̃_R, q̃_M, λ̃ without reducing d̃_S, audit the sign boundary of 1 - d̃_S in Eq. (3) under dual BRAFi+MEKi (strictly positive for all doses iff d_S ≤ 1/2, turning negative at high doses when d_S > 1/2), and verify the exact Bliss Independence survival identity CI = (1 - R_1)(1 - R_2) - (1 - R_12) (Eq. 16).

**등록 질문**  Establishing sharp analytical bounds on the progression-free survival hitting-time distribution T_PFS = inf{t : C_S(t) + C_R(t) + C_M(t) ≥ C_Th} (Eq. 12) for the full 5D coupled Wiener–Poisson jump-diffusion SDE with adaptive intermittent BRAF+PI3K dosing schedules remains open.

**고정한 식**  Δ(S+R+M)=K(q̃M M−qM d̃S S) | S⁺=(1−qM K)S, R⁺=(1−q̃M K)R

모형의 최초 진행 시점 전에 세포 수가 음수가 될 수 있다. 이탈 전에 확인되는 진행 사건과 이탈 이후의 불확실성을 분리했다.

**형식증명 (Lean 4)**  공유 점프에서 총량의 변화와 비음수 유지 조건, 음수 반례, 전달률을 제한하는 보정과 관측 가능 확률의 구간을 증명했다. [명제](../lean/BioProblems/Statements/DisseminationExit.lean) · [증명](../lean/BioProblems/Proofs/DisseminationExit.lean)

**수치·기호 검증 (SymPy)**  세 성분의 점프를 더해 이동항 소거를 확인하고 1.6 미만에서의 이탈 사례와 제한한 점프식을 대조했다. [검증 코드](../certificates/mathematical-modeling-therapy-induced-01038srep22498/verify.py) · [인증서](../certificates/mathematical-modeling-therapy-induced-01038srep22498/certificate.json)

**별도 수학 논증**

Eq. 1–3의 같은 점프 직전 S,R>0에서 두 원발 성분이 음수가 되지 않을 필요충분조건은 KqM≤1 및 Kq̃M≤1이다. M≥0과 0≤d̃S≤1이면 세 번째 성분은 비음수다. 두 주영역 중 하나가 0이면 해당 제약은 생략한다. S1의 qM=0.0001에서 K>10000이면 S가 음수가 된다. 이 K는 생리적 관측치가 아니라 Eq. 4의 비제한 확산이 허용하는 상태이다.

존재 가능성도 별도로 확인한다. 독립인 각 Wiener 구동을 택하고 첫 투약 구간에 양의 유입이 있는 허용 일정을 생각하자. 첫 점프 전 M=0, D는 적분인자에 의해 양수가 된다. S,R,K의 로그를 취하면 양의 내부에서 매끄러운 드리프트와 상수 확산을 갖는다. 짧은 구간에 S,R은 초기값 0.2, 0.001 근방에 두고 K를 0.1에서 11000까지 매끄럽게 올리는 기준 경로를 택한다. 각 로그 방정식에서 원하는 경로에서 누적 드리프트를 뺀 뒤 양의 확산계수로 나누면 연속 구동 경로가 된다. D는 지수 적분인자 공식을 사용한다. 이 콤팩트 경로 주변에서는 국소 Lipschitz성과 Grönwall 부등식으로 경로가 구동에 연속이고, 브라운 운동은 이 유한한 관 안에 양의 확률로 들어간다. 투약 중 유효 신호가 양수이면 Eq. 11의 강도도 양수이고 유계이므로 K>10000일 때 첫 점프가 올 조건부 확률이 양수다. M=0인 첫 점프에서 총량은 증가하지 않으므로 진행 경계 1.6에 도달하기 전에 이탈한다. 강도가 항상 0이거나 확산이 퇴화한 경우에는 이 경로 논증을 적용하지 않는다.

비음수 상태공간을 벗어나는 시각을 E라 하면 시각 t까지 이탈보다 앞서 확인된 진행 확률 A와 선행 이탈 확률 B를 구분할 수 있다. 동시 사건은 정한 우선순위로 한쪽에만 센다. 이탈 이후의 결과를 자유로 두는 경우 A≤F(t)≤A+B이고 양 끝은 미관측 사례를 각각 모두 제외하거나 포함한 정보 한계다. 이는 특정 보정 모형의 최적경계가 아니다.

**오식 감사**  Eq. 4의 Kmax는 확산의 강제 상한이 아니다. Kq와 Kq̃를 해당 전달항마다 min(1,Kq), min(1,Kq̃)로 바꾸면 0≤d̃S≤1에서 점프의 비음수성을 복구한다. 이 변경은 별도 모형이다. 원문의 국소 유일성 설명만으로 전역 비음수성이 따르지 않는다.

**문제 분해 (로드맵)**  원문이 지정하지 않은 이탈 후 처리를 임의로 정하지 않았다. 적응형 일정 전체의 날카로운 도달 확률 상하한과 원문 상태공간의 전역 해석은 남는다.

원문 파일 SHA-256  `df623e8df5f6ad66871b9e12d4a084a7a9c30ecd928a146588d54e93f446c85f`

## 줄기세포가 자리 경쟁으로 소멸할 때까지 걸리는 시간 · [licensing-niche-competition-spermatogenesis-01242dev202796](https://bioproblems.org/api/problems/licensing-niche-competition-spermatogenesis-01242dev202796)

**부분 해결** · [원문](https://doi.org/10.1242/dev.202796) · PMC11829763, Supplement Eqs. S18 and S21–S26, stochastic implementation of vSL · 인용 2 · RCR 0.37 (기등록)

**등록 수리 명제**  For the García-Tejera et al. (2025) licensing (`SL`, Eqs. 1–2) and niche-competition (`vSL`, Eqs. 3–4) stem cell models and Van Kampen LNA system (Eq. 5): (1) prove for the SL model with k_3* = (α - 1)n_S*/n_L* and k_4* = n_S*/(2 n_L*²) that positive de-licensing holds iff α > 1, (n_S*, n_L*) is the unique strictly positive equilibrium, and its Jacobian satisfies tr(J_SL) < 0 and det(J_SL) > 0 for all α > 1; (2) prove that (σ_S², cov, σ_L²) from Eq. (5) with A = 2(α - 1)[(α - 1)(n_L* + n_S*) + 2 n_S*] exactly solves the 2×2 LNA Lyapunov equation J_SL Σ + Σ J_SL^T + D = 0, and formally expose a **published erratum in Eq. (5)**: summing σ_{S+L}² = σ_S² + σ_L² + 2 cov yields numerator constant term 2(2 n_S* + n_L*)² = 8 n_S*² + 8 n_S* n_L* + 2 n_L*², whereas the printed Eq. (5) states `+ 8` (matching only when 2 n_S* + n_L* = 2 and strictly underestimating true fluctuations for every realistic niche, e.g. numerator gap 7,680 at n_S* = 18, n_L* = 26); moreover prove strict super-Poissonian fluctuation floors σ_S² > n_S*(2 n_L* + 3 n_S*)/(2(n_L* + n_S*)) > n_S* and σ_{S+L}² > (3/2)(n_S* + n_L*) for all α > 1 with exact α → +∞ limits (`Filter.Tendsto`), explaining why licensing alone cannot suppress fluctuations; (3) prove for the vSL model (Eqs. 3–4) with niche carrying capacity N > n_S* that positive de-licensing relaxes to α > 1 - n_S*/N, (n_S*, n_L*) is an exact equilibrium, and tr(J_vSL) < 0, det(J_vSL) > 0 unconditionally.

**등록 질문**  Deriving exact closed-form mean extinction times and large-deviation WKB quasi-stationary distributions for the discrete stochastic vSL niche-competition master equation across finite carrying capacities N ≥ 50 remains open.

**고정한 식**  v=1−s/N, rates=(sv,as,bℓv,cℓ(ℓ−1)) | Δ(s,ℓ)=(1,0),(−1,1),(1,−1),(0,−2)

허가된 줄기세포 수가 무한히 커질 수 있는 모형에서 유한한 평균 소멸 시간을 증명하고 유한 행렬식의 증가극한으로 표현했다.

**형식증명 (Lean 4)**  총 세포 수의 음의 드리프트 경계, 보충식의 음이항 확률 반례와 모양 모수 1에서 정규화한 급수의 합을 증명했다. [명제](../lean/BioProblems/Statements/StemNicheExtinction.lean) · [증명](../lean/BioProblems/Proofs/StemNicheExtinction.lean)

**수치·기호 검증 (SymPy)**  두 구획의 변화량, 큰 계에서의 해밀토니안 미분, 음이항 평균과 정규화, N=50의 작은 절단계에서 행렬식 비와 역행렬 해를 확인했다. [검증 코드](../certificates/licensing-niche-competition-spermatogenesis-01242dev202796/verify.py) · [인증서](../certificates/licensing-niche-competition-spermatogenesis-01242dev202796/certificate.json)

**별도 수학 논증**

S21–22의 시간 단위를 사용하고 a,b,c>0, N≥50, 0≤s≤N, ℓ≥0 정수로 둔다. 상태변화는 위 순서이다. 총량 W=s+ℓ이 증가하는 사건은 출생뿐이며 강도는 N/4 이하이다. 따라서 유한 시간에 W는 유한하고 그 범위 안에서는 모든 전이율이 유한하여 폭발하지 않는다. 생성자는 QW=sv−2cℓ(ℓ−1)이다. 큰 정수 L을 2cL(L−1)≥1+N/4로 잡으면 ℓ<L인 유한집합 바깥에서는 QW≤−1이다. 정지시간을 유한 상자와 유한 시간으로 절단한 뒤 Dynkin 공식을 쓰고 극한을 취하면 집합까지 평균 복귀시간은 초기 W 이하이다.

유한집합에서 모든 s를 ℓ로 바꾸고 쌍을 제거하면 총량이 짝수일 때 소멸한다. 한 개가 남으면 다시 s로 이동시킨 다음 한 번 출생시켜 짝수를 만들 수 있다. 각 경로는 양의 확률을 갖고 출발점이 유한하므로 한 시도에서 주어진 유한 시간 안에 성공할 확률에는 공통 양의 하한이 있다. 실패 후에도 출생 상계 때문에 복귀까지 무조건부 기대 비용이 균일하게 유한하다. 강한 마르코프 성질과 기하급수 상계로 평균 소멸 시간이 유한하다. 영점은 흡수점이다.

0<W≤m에서 외부 또는 영점으로 갈 때 죽이는 생성자를 Qm이라 둔다. 대각항에는 외부로 나가는 강도도 포함한다. 행렬 A=−Qm의 i열을 모두 1인 열로 바꾼 행렬을 Aᵢ라 하면 EᵢT₀=limₘ det(Aᵢ)/det(A)이다. 유한계의 일차방정식과 경로별 정지시간 단조수렴을 썼다. N 자체로 ℓ를 자르지 않았다. k₄/k₁=κ/N으로 스케일링하면 밀도 (x,y)의 형식적 해밀토니안은 x(1−x)(exp u−1)+ax(exp(v−u)−1)+by(1−x)(exp(u−v)−1)+κy²(exp(−2v)−1)이다. 이 식만으로 준정상분포를 얻었다고 보지 않는다.

**오식 감사**  보충자료 S18의 분자 (k+r+1)!는 r=1,q=3/4에서 P(0)=3/2를 준다. 올바른 계수는 Γ(k+r)/(Γ(r)k!)이다. (1−z)^(−r)의 이항급수에 z=1−q를 대입하면 r>0, 0<q≤1에서 합이 1이다. S22의 ℓ(ℓ−1)와 큰 수 근사 ℓ²도 구별했다.

**문제 분해 (로드맵)**  절단 극한을 없앤 평균 시간의 닫힌식과 흡수 경계를 포함한 대편차 준정상분포의 유도가 남는다.

원문 파일 SHA-256  `850668ade0bb1f36940ad0292ae5500dacdc1ed020d2d1ba8b289e1102231196`

## 상처 주위 신호가 모양을 유지한 채 이동할 수 있는지 판정 · [mathematical-intercellular-signaling-during-jjtbi201005029](https://bioproblems.org/api/problems/mathematical-intercellular-signaling-during-jjtbi201005029)

**완전 증명** · [원문](https://doi.org/10.1016/j.jtbi.2010.05.029) · PMC4403800, Eqs. 18–28, Steady States & Traveling Fronts, Fig. 7 · 인용 8

**등록 수리 명제**  One MAPK "wave" that originates immediately after injury, propagates deep into the cell sheet, away from the edge, and then rebounds back to the wound interface. In this work, we develop a minimal mathematical model that reproduces the observed behavior.

**등록 질문**  We explore the mathematical properties of the model and look for traveling wave solutions consistent with the experimentally observed MAPK activity patterns.

**고정한 식**  πs=Hₘ(p(x,t−τ)) exp(−λx²) for t≥τ | πp=Hₙ(l+γs), Hₙ(u)=uⁿ/(cAⁿ+uⁿ)

실제 공간 감쇠가 있는 전체 상처 모형에는 모양을 보존하는 비정지 진행파가 없다. 저자가 따로 둔 일정한 활성산소·계단반응 극한에서는 속도가 유일하게 정해진다.

**형식증명 (Lean 4)**  동일한 이동 좌표에서 세 시점의 신호원이 같을 수 없음을 증명했다. 공간 재척도, 가중 임계점과 Hill 식의 경계값도 확인했다. [명제](../lean/BioProblems/Statements/EpithelialWaveObstruction.lean) · [증명](../lean/BioProblems/Proofs/EpithelialWaveObstruction.lean)

**수치·기호 검증 (SymPy)**  이동 좌표의 신호원 미분, 계단 극한의 경계 반례와 속도 0에서 적분값 1/2을 확인했다. [검증 코드](../certificates/mathematical-intercellular-signaling-during-jjtbi201005029/verify.py) · [인증서](../certificates/mathematical-intercellular-signaling-during-jjtbi201005029/certificate.json)

**별도 수학 논증**

Eq. 19 및 23을 함께 보자. λ>0, 유한 지연, 양의 Hill 모수에서 전체장이 ξ=x−vt와 z만의 함수라면 경계식 s−νs_z도 ξ만의 함수다. 그런데 t≥τ에서 우변은 Hₘ(P(ξ+vτ))exp[−λ(ξ+vt)²]이다. 비자명한 전선의 활성점에서는 첫 인자가 양수다. 그 점을 따라 연속한 세 등간격 시각에 지수항이 같으려면 x²=(x+vΔt)²=(x+2vΔt)²이어야 하고 이는 vΔt=0을 준다. 내부의 짧은 구간만으로 충분하다. 초기 p와 리간드가 전부 0인 실험 초기조건도 처음부터 비자명한 평행이동 해일 수 없다. 일정 속도의 이동은 진행 방향의 반전을 표현할 수도 없다. 정지해나 비활성 해는 움직이는 전선이 아니다. Fig. 7의 뒤쪽 파면이 진행파처럼 보인다는 관찰을 반박하지 않는다.

논문이 별도로 묻는 일정 활성산소와 무한 Hill 지수의 평면 전선도 구할 수 있다. 전 직선에서 감소하는 단일 전이와 유계 반공간 해를 고려하고 θ=cA−γs를 둔다. 경계 활성이 ξ<0의 지시함수라면 Eq. 24의 유계해는 P(ξ)=E[1{ξ+vU<0}], U는 평균 1인 지수변수다. 경계 한 점에서의 값은 적분에 영향을 주지 않는다. 독립인 평균 1의 지수변수 A를 취하고 T를 높이 z+αA에서 시작한 분산률 2인 브라운 운동의 0 첫 도달 시간으로 둔다. L(ξ,z)=E[P(ξ+vT+√(2T)Z)], Z는 독립 표준정규변수다. 고정 높이에서 이 첫 도달 평균은 생성자 ∂ξξ+∂zz+v∂ξ의 Dirichlet 해이다. 높이에 대해 지수평균을 부분적분하면 L−αL_z=P이다. 유계 해의 유일성은 Dirichlet 문제에서 정지시킨 유계 마팅게일과 높이 방향 1차식의 유계해 유일성으로 따른다.

z=0에서 L(0,0)=E[Φ(−v(T+U)/√(2T))]이다. α>0이므로 T는 거의 확실히 양의 유한값이다. Φ는 표준정규 누적함수다. 우변은 지배수렴에 의해 연속이고 엄격히 감소하며 양 끝 극한이 1과 0이다. 따라서 0<θ<1일 때 유일한 속도가 있고 θ=1/2에서만 정지한다. 공간 방향으로도 엄격히 감소하므로 가정한 경계 활성과 일치한다. θ가 양 끝 또는 밖이면 유한 속도의 연결 전선이 없다. 뒤집은 전선은 공간 반사로 얻는다. 이 해는 세포층에서 전선을 잇는 축약 문제의 해이다. 원문 Eq. 1처럼 고정 ξ에서 z→∞의 영 경계까지 요구하면 위 표현의 극한은 v>0, v=0, v<0에서 각각 0, 1/2, 1이므로 이 방향의 v>0만 남는다. 공간 감쇠를 없애되 활성산소를 동적으로 유지하는 다른 매개변수 연구는 여기서 상정한 원문 감쇠 모형과 구별한다.

**오식 감사**  Eq. 27에서 입력=임계값이면 유한 n에서부터 1/2이다. 인쇄대로 H(0)=1이면 θ=1/3은 Eq. 26의 해가 아니다. Eq. 18의 γ는 s에 흡수할 때만 생략된다. X=ℓx라면 Eq. 9의 계수는 kₓℓ²이다. 예를 들어 ℓ=2일 때 단순 길이 배수와 다르다. Eq. 28의 하한 αv를 그대로 쓰면 0<α<1, v>0에서 q(q−v)<0인 구간이 있어 실수 적분이 되지 않는다. 별도 확률 표현으로 속도를 구했다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `936b7d616700cf43094c9b3355e1900e3c883b5b12505ee569de46b1f8d8ae76`

## 폐 방사선량 분포로 조직 손상 곡선을 역산할 수 있는 범위 · [extracting-normal-lung-dose-31915560176719](https://bioproblems.org/api/problems/extracting-normal-lung-dose-31915560176719)

**부분 해결** · [원문](https://doi.org/10.1088/0031-9155/60/17/6719) · PMC4761430, Methods §2.2–2.3, Eq. 1 and Fig. 4 · 인용 4

**등록 수리 명제**  In conventionally fractionated radiation therapy for lung cancer, radiation pneumonitis' (RP) dependence on the normal lung dose-volume histogram (DVH) is not well understood.

**등록 질문**  In conventionally fractionated radiation therapy for lung cancer, radiation pneumonitis' (RP) dependence on the normal lung dose-volume histogram (DVH) is not well understood.

**고정한 식**  C(D)=∫_D^∞ f(u)du, f=−C′ | G=P(0)C(0)+∫₀^∞ C(D)P′(D)dD

누적 선량분포의 부호를 고치고 89개 분포를 정확히 맞추더라도 일반 손상 곡선이 유일하지 않음을 보였다.

**형식증명 (Lean 4)**  지수분포의 부호 반례와 올바른 미분식, 부분합 변환, 두 관측·네 구간에서 보이지 않는 변화량을 증명했다. [명제](../lean/BioProblems/Statements/LungHistogramInverse.lean) · [증명](../lean/BioProblems/Proofs/LungHistogramInverse.lean)

**수치·기호 검증 (SymPy)**  적분값과 경계항, 끝값을 고정한 단조 손상 곡선 두 개가 관측에서 일치하는 예를 대조했다. [검증 코드](../certificates/extracting-normal-lung-dose-31915560176719/verify.py) · [인증서](../certificates/extracting-normal-lung-dose-31915560176719/certificate.json)

**별도 수학 논증**

유한 양의 선량측도 μ, C(D)=μ([D,∞))에 대해 P(D)=P(0)+∫₀ᴰR(x)dx라 둔다. R≥0이면 적분 순서를 바꾸어 위 G를 얻는다. 이 방식은 점질량에도 적용된다. P(0)=0일 때 Eq. 1 그대로다. 총량을 일정하게 맞춰도 원문이 쓰는 최댓값 정규화가 절대 규모를 추가로 없앤다.

89개 μᵢ에 대해 선량 구간 내부의 서로 겹치지 않는 90개 매끄러운 범프 함수를 잡는다. 각각의 적분 벡터는 89차원이므로 영이 아닌 선형결합 h의 적분벡터가 0이다. 지지가 분리되어 h 자체는 0이 아니다. 그 구간에서 값이 0과 1 사이에 있고 기울기가 양의 하한을 가진 기준 확률곡선 P에 대해 충분히 작은 ε>0을 택하면 P±εh는 같은 끝값, 단조성, 모든 Gᵢ 및 모든 절단점의 이진 분류를 보존한다. 이는 비모수적 식별성 반례다. 원문의 제한된 4구간 후보군에서의 최적값과 구별한다.

**오식 감사**  §2.2의 DVH=+cDVH′에는 음의 부호가 필요하다. C=exp(−D)에서 인쇄식은 음의 밀도가 된다. P(0)이 양수이면 Eq. 1에도 경계항이 필요하다.

**문제 분해 (로드맵)**  실제 89명별 선량표와 반응값에 대한 제한 후보군의 최적화 및 저선량 민감성의 임상 판별은 남는다.

원문 파일 SHA-256  `1408eeb022f237e45ffcd5b1db5c5a7c6a2a42631a62ba5cc215b3e7131c03ad`

## 면역세포의 종양 접근과 우연한 이동을 구별하는 조건 · [inferring-long-range-interactions-190710284](https://bioproblems.org/api/problems/inferring-long-range-interactions-190710284)

**부분 해결** · [원문](https://arxiv.org/abs/1907.10284) · arXiv:1907.10284, force and sign models, apprProb and both triplet log likelihoods · 인용 OpenAlex 2 (arXiv:1907.10284)

**등록 수리 명제**  Nevertheless, it remains unclear whether the immune cells find their targets by chance, or if they approach them 'on purpose', using remote sensing mechanisms such as chemotaxis.

**등록 질문**  Nevertheless, it remains unclear whether the immune cells find their targets by chance, or if they approach them 'on purpose', using remote sensing mechanisms such as chemotaxis.

**고정한 식**  2q(r)−1=s exp(−r/d) | log f_cart=−2 log w−r²/(2w²)+κ cos θ−log(2πI₀(κ))

두 가지 거리에서 접근 확률을 알면 상호작용 강도와 범위를 분리할 수 있다. 힘 모형에서는 변위의 면적 밀도와 극좌표 밀도를 혼용하면 후보의 순위가 바뀐다.

**형식증명 (Lean 4)**  0이 아닌 강도에서 두 거리의 유일성, 극좌표 반지름 인자 소거 및 순위 반전 부등식을 증명했다. [명제](../lean/BioProblems/Statements/TumourApproachLaw.lean) · [증명](../lean/BioProblems/Proofs/TumourApproachLaw.lean)

**수치·기호 검증 (SymPy)**  두 거리의 야코비안, 극좌표 면적 변환, 무방향 분포 정규화와 두 후보의 순위를 확인했다. [검증 코드](../certificates/inferring-long-range-interactions-190710284/verify.py) · [인증서](../certificates/inferring-long-range-interactions-190710284/certificate.json)

**별도 수학 논증**

거리 r<R에서 a=2q(r)−1, b=2q(R)−1이면 s≠0에서 a,b의 부호가 같고 |a|>|b|이다. d=(R−r)/log(a/b), s=a exp(r/d)로 복원한 뒤 |s|≤1이어야 한다. 둘 다 0이면 s=0이고 범위는 식별 불가하다. 하나만 0이거나 부호가 다르면 유한 양의 d에 맞지 않는다. 한 거리만 보면 일반적으로 무한히 많은 조합이 남는다. 방향을 정할 수 없는 동률은 베르누이 표본에서 구별해야 한다.

힘 모형에서 관측 변위에서 예측 이동을 빼는 변환은 평행이동이다. 잔여 반지름과 각으로 바꾸면 면적요소가 r dr dθ이므로 Rayleigh 밀도에 있는 r이 소거된다. 원점에서의 밀도값은 영측도 선택이다. κ=0, w=1에서 잔여 반지름이 각각 1/2와 1인 두 후보의 면적밀도비는 exp(3/8)>1이나 극좌표식의 비는 exp(3/8)/2<1이다. 좌표 보정은 이동량을 모수로 바꾸는 힘 모형에서 특히 중요하다.

**오식 감사**  원고의 전체 방향 밀도는 2πI₀로 정규화했지만 이후 로그식은 2I₀를 사용한다. 전체 각에서는 π를 복원해야 한다. 고정 표본의 상수항 차이와 모수 의존적인 반지름 항을 구별했다.

**문제 분해 (로드맵)**  실제 관측에서 시공간적으로 다른 자연 운동과 원거리 유도를 분리해 암세포 접근의 원인을 결정하는 문제는 남는다.

원문 파일 SHA-256  `29b78678c8e429370a9606363d40ae48f8a5a6ac6fd851dd2b7ee26b2c7d99fd`

