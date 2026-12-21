# Track B 52 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 종양의 혈관과 조직 사이 압력·유량 보존 · numerical-interstitial-fluid-flow-coupled-nalpone0067025

**부분 해결**  [원문](https://doi.org/10.1371/journal.pone.0067025) · PMC3694139, Eqs 1–3, 8–16, Fig. 6 and numerical method

**등록 범위** Simultaneous blood and interstitial flow with oncotic offsets, parent pressure, no flux on three sides, variable viscosity, phase separation and vascular remodeling.

혈관 압력을 고정했을 때 조직 압력의 유일성과 상하한을 얻고, 혈관과 조직을 보존적으로 연결할 때 압력 기준점이 필요한 조건을 구했다.

Put w=σs(πb−πi). For prescribed averaged blood pressure, multiply the difference of Eq. 14 for two solutions by their interstitial pressure difference u. The three no-flux edges and fixed left pressure remove all boundary terms. Integration gives ∫K|∇u|²+∫(Lp S/V)u²=0, interpreting the second coefficient as zero outside sources. Positive bounded-below conductivity and the fixed trace give uniqueness on the connected domain. The same weak form is coercive by Poincaré, so bounded source and admissible boundary data give existence. Testing with positive and negative truncations bounds the solution between the extrema of the fixed trace and the effective source pressures Pb−w.

With axial conductance g, tissue conductance h and leakage l=πDL Lp, solve g(B−x)=l(x−y−w)=h(y−T). This gives the stated series law at positive conductances and zero leakage flux at l=0. For a conservative two-way discretization the Hessian quadratic form is the sum of positive edge weights times squared pressure differences, with offsets absent. A pressure average on an edge must be paired with the transposed distribution of the leakage into the nodal balances. With node-to-node exchanges, null vectors are exactly constants on unanchored connected components. In the general averaging case the criterion is that no componentwise constants satisfying all averaging constraints survive the imposed traces. Positive definiteness then gives a unique solution. This conditional network argument does not assume that nonlinear rheology has frozen coefficients throughout the original iteration.

**오식·해석 감사** 혈관 측 식은 구간 평균 압력을 사용한다. 양쪽이 같은 유량을 반대 부호로 받는 조건을 명시했다.

**형식증명 (Lean 4)** 한 혈관과 조직 사이의 유량을 소거해 구하고 같은 경계값에서 해가 유일함을 보였다.

**수치·기호 검증 (SymPy)** 행렬식, 혈관에서 나간 양과 조직에 들어간 양의 일치, 에너지 항등식을 확인했다.

**남은 필수 분기** 원문의 지름 재조정과 분기 혈구 분배까지 포함한 비선형 결합의 수렴과 수치 결과.

## 암세포 접착력이 증식에 유리해지는 조건 · dual-role-cell-cell-adhesion-190611292

**부분 해결**  [원문](https://arxiv.org/abs/1906.11292) · eqs pone, poneA and ptheory, Appendix interaction forces, Fig. nvst

**등록 범위** Absolute pressure from contact, empirical overlap and neighbor laws, mean pressure minimum and individual threshold control of proliferation over the simulation interval.

평균장 근사의 최적 접착력을 전역적으로 재증명했다. 개별 압력의 분포가 달라지면 평균 압력 최소와 증식률 최대가 다를 수 있다.

For h>0 the stated force and area approximation implies p₁=|J√h−Bf|/C. At J=B=C=1, h=1, f=2 the signed expression gives −1 instead of 1. At h₀=(Bf/J)²>0 the slopes are opposite with magnitude J²/(2CBf). To first order the absolute deviation must be used on either side. A mean displacement is not in general a mean absolute displacement.

In the positive fitted regime take the two linear empirical laws as given. The excess of Ωp_t above its value at f₀ is αβ(f−f₀)²/f. The derivative changes sign there, so restricting f to a closed positive interval clips f₀ to that interval. With either leading coefficient zero the remaining variable term is monotone or constant. The singular formula at zero adhesion is outside the expansion. Even with the same threshold, pressures (0,3) give one growing cell at threshold 2.5, whereas (2,2) give two at higher average pressure. Units may be rescaled together. No contradiction with the particular numerical peak follows.

**오식·해석 감사** 힘의 절댓값 때문에 균형점의 양방향 미분은 없다. 제시된 미분은 오른쪽에서만 성립한다.

**형식증명 (Lean 4)** 절댓값 생략의 반례와 보정식, 양의 접착력에서 근사 평균 압력의 유일한 전역 최솟값을 증명했다.

**수치·기호 검증 (SymPy)** 균형 겹침 거리, 오른쪽 미분, 압력 차이 및 문턱 반례를 점검했다.

**남은 필수 분기** 실제 개별 세포 압력 분포와 성장·분열·사멸 동역학에서 7.5일째 증식 최댓값을 유도하는 단계.

## 전립선암 골전이에서 라듐 효과의 시간·거리 변화 · agent-based-model-prostate-1288502007084w

**부분 해결**  [원문](https://doi.org/10.1186/s12885-020-07084-w) · PMC7325060, Eqs 2–8, Fig. 4 and calibration text

**등록 범위** Time-dependent and distance-dependent probability model, fitted error metric, particle geometry, response and relapse.

인쇄된 시간상수와 오차식에 각각 반례를 제시했다. 확률 범위를 보존하는 시간·거리 결합식도 구했다.

The manuscript gives an eleven-day half-life but assigns τ=−0.06 to exp(−t/τ). At t=0.06 the mask is e. For positive half-life H the unique positive time constant is H/log 2. A negative coefficient in exp(−0.06 t) would instead be a rate, with a different half-life. The logistic solution displayed above holds for positive initial value on the interval where the denominator is positive. At zero initial value the zero solution is separate. In Eqs. 4 and 5 both inverse probabilities interpolate as (1−ζ)/α+ζ/φ. For ζ in [0,1] this stays between the endpoint inverses. Thus strictly positive probability endpoints at most one suffice. If both pairs of mitosis and apoptosis probabilities sum to at most one, their interpolants do too by the weighted harmonic-arithmetic mean inequality. At φ=0 the printed quotient is undefined, with continuous limit zero for ζ>0.

Eq. 7 computes Σ|eᵢ|/√N. Correct RMSD is √(Σeᵢ²/N). For two residual vectors proportional to (1.5,0) and (1,1) the former wins by the printed criterion and loses by RMSD. Scaling both by 0.1 retains the comparison in the probability range. The two criteria need not select the same parameters.

**오식·해석 감사** 식 8의 −0.06을 시간상수로 쓰면 활동이 증가한다. 식 7의 합은 제곱근 밖에 있다. 실제 프로그램 구현은 확인하지 못했다.

**형식증명 (Lean 4)** 음의 시간상수 반례와 반감기 보정, 두 잔차 집합에서 적합 순위가 바뀌는 반례, 제곱평균제곱근의 보정식을 증명했다.

**수치·기호 검증 (SymPy)** 로지스틱 거리식, 역수 보간, 감쇠 방향과 두 손실함수의 순위 역전을 확인했다.

**남은 필수 분기** 보정한 두 식으로 원자료를 다시 적합하고 공간 모의실험의 재발 예측을 검증하는 단계.

## 약을 먹은 기록이 빠졌을 때 남은 양의 복원 · handling-missing-dosing-history-01002psp412374

**부분 해결**  [원문](https://doi.org/10.1002/psp4.12374) · PMC6363138, Methods, MDM and CIM, displayed equations 2–6

**등록 범위** One-compartment first-order elimination and absorption, oral and IV routes, multiple missing histories, mixture/population error and initialization.

정맥 투여와 경구 투여를 구분해 첫 관측이 충분한 조건과 빠진 흡수량의 복원식을 구했다.

For fixed V>0 and known first-order rates a>0,k≥0 subtract the response to known subsequent inputs. In the central-only IV case C₀V gives the exact remaining state from a noise-free observation. For oral dosing let G₀ be the remaining available amount in the depot. Integrating X′+kX=aG₀ exp(−at) gives the displayed coefficient D(t) multiplying G₀, strictly positive for t>0 by the integral even at a=k>0. Thus central concentration alone cannot distinguish two depot states. The exact correction is G₀=V(C(t)−exp(−kt)C₀)/D(t). With a zero absorption rate no future central measurement observes that depot. Repeat after each isolated gap provided no further unknown input intervenes between the paired samples. Multiple histories can have identical states, for instance older and newer IV doses with equal decayed amounts.

With concentration error e at initialization, propagation from the central state alone gives amount error V e exp(−kt)−G₀D(t). Even with independent zero-mean error the omitted term remains. A mixture on the initial central amount does not supply the missing state. For RMSE 2 and complete-case RMSE 4 the standardized value is 1/2, contradicting a literal reading of the repeated RMSE label.

**오식·해석 감사** 마지막 오차식 왼쪽은 본문 정의대로 표준화한 sRMSE여야 한다. 분모가 0이면 이 비율을 정의할 수 없다.

**형식증명 (Lean 4)** 첫 관측의 비식별 반례, 두 관측의 유일 복원, 초기화 오차와 표준화 표기 반례를 증명했다.

**수치·기호 검증 (SymPy)** 흡수·제거 방정식의 해와 중복 속도 극한, 두 관측의 행렬식을 확인했다.

**남은 필수 분기** 개인별 속도·분포 용적까지 미지인 혼합집단의 모수 추정 오차와 네 가지 결측 사례의 비교.

## 만성 두드러기의 히스타민 신호와 피부 팽진 · mathematical-based-morphological-class-43856023004048

**부분 해결**  [원문](https://doi.org/10.1038/s43856-023-00404-8) · PMC10696082, Eqs 4–13 and Figs. 1–3

**등록 범위** Coupled source, inhibition, leakage and diffusion on the stated compartments, eruption readout, five observed morphologies and classification.

히스타민이 늘어도 조직인자 생성이 감소할 수 있는 조건과, 같은 팽진을 만드는 모수 변환을 구했다.

Let x be total local histamine. With b=α_T0>0 and c=γ_T0>0, the sign of F′ is the sign of c[b+(1−α)x²](b+x²)−2α b x²(c+x). At α=1 this is b(cb−cx²−2x³), strictly decreasing from positive to negative. For 0≤α<1 the leading term is positive, so there is no permanent decreasing tail. The leakage derivative β L(1−L/γ_C) is bounded by βγ_C/4 for β>0 with equality exactly at Tsw.

For any z>0 rescale tissue factor T, its initial and boundary data, Tsw, δ_T and γ_T by z, and divide β and γ_B by z. In Eqs. 5–13 the tissue-factor equation scales by z, basal and mast histamine and coagulation equations are unchanged and the leakage exponent is identical. Eruption readout from coagulation and histamine therefore cannot identify this scale even with a full movie unless independent measurements constrain it. The transformation applies with the same spatial masks. The measured calibration parameters can break that symmetry.

**오식·해석 감사** 완전 억제에서 얻은 단일 정점 결론은 부분 억제로 자동 확장되지 않는다.

**형식증명 (Lean 4)** 완전 억제에서 극값을 결정하는 다항식의 단조성, 누출 기울기의 상한 및 농도 단위 변환을 증명했다.

**수치·기호 검증 (SymPy)** 일반 억제 계수에서의 도함수와 누출 함수의 최대 민감도를 확인했다.

**남은 필수 분기** 비균일한 세포 분포와 확산에서 다섯 가지 형태가 나타나는 조건과 환자 분류의 예측력.

## 암 줄기세포의 분화 지연과 방사면역치료 평형 · cancer-treatment-radioimmunotherapy-in-4159802647796w

**부분 해결**  [원문](https://doi.org/10.1038/s41598-026-47796-w) · PMC13230961, Eq. 1 and Table 2, equilibria E(1)–E(3), Eqs 4–11

**등록 범위** All nonnegative untreated equilibria, delayed stability, treatment terms, oxygen dependence and population control in the full model.

무치료 평형을 빠짐없이 재분류했다. 활성 평형이 존재하면 모든 유한 지연에서 불안정하며, 무종양 상태의 선형 안정성 문턱은 지연과 무관하다.

Use positive parameters in Eq. 1 and nonnegative constant histories. Set M(S)=(γ/α)exp(−S/S₀), Q₀=q(M(0)), Q∞=q(0). The latter is the lower asymptote of q(M(S)) as S grows, not q₀. At S=0 both D and a must vanish and m=M(0). At positive S adding the two balance equations gives D=εS/d and substitution gives 2dp+q=d. On a=0, p=0 so there is exactly one positive equilibrium iff Q∞<d<Q₀. Equalities give no finite positive root. The displayed arbitrary m₂ cannot be correct. For instance choosing any positive S with q(M(S))≠d violates balance.

On a>0, S>α/β and a=α/(βS−α). The residual 2d p(εS/d,a)+q(M(S))−d is strictly decreasing. Its limits are 2d/(1+ψεα/(dβ))+q(M(α/β))−d and Q∞−d. Exactly one positive active equilibrium exists iff the former is positive and the latter negative. At the paper's ε=1 put k=ψα/(dβ)<1. The printed a₃ root solves η(1−k)a²−[1+k(1+η)]a−k=0, equivalently 2p=1. This misses q>0 and gives a strictly positive stem-cell residual. This correction is independent of τ. For a prescribed constant treatment R≥0 replace D/S by c=(ε−υR)/(d+θR). When c≤0 no positive equilibrium is possible since p<1. Otherwise replace the residual by 2εp(cS,a)+c q(M(S))−ε−υR. Each branch again has exactly one interior root precisely for strictly opposite endpoint signs in decreasing order.

At zero treatment the disease-free characteristic factor apart from two stable roots is (z+ε)(z+d+Q₀)−2εQ₀ exp(−τz). For Q₀<d the modulus of the polynomial exceeds the delay term throughout Re z≥0. For Q₀>d the real characteristic function crosses zero on the positive axis. Equality gives zero, with strict modulus inequality at all other imaginary frequencies. For the inactive positive state, put K=Dq′(m), c=γ exp(−S/S₀)/S₀. After removing the stable a mode, P=(z+ε)(z+d+q)(z+α), Q=2εq(z+α)−Kc(z+d). Imaginary crossings require |P(iω)|²=|Q(iω)|² and exp(−iτω)=P(iω)/Q(iω), with no zero root as Kcd>0. These tests alone do not assert stability.

For the active state consider the Jacobian on constant histories, which is the negative of the characteristic matrix at zero. Replace row two by the sum of rows one and two. Eliminating D,a,m via the last three equations has triangular pivot block with diagonal −d, βSa/(1+a)², −α. Its determinant is positive. The remaining derivative is εS/d times the strictly negative residual derivative. Thus the four-dimensional characteristic determinant at zero is negative and becomes positive for sufficiently large positive real z for every finite nonnegative delay. A positive real mode follows. None of this treats the oxygen field as constant during the actual time-dependent simulation.

**오식·해석 감사** 식 1에서 microRNA 농도는 임의로 정할 수 없다. 양의 평형에는 탈분화 항이 남으므로 인쇄된 세 평형 목록을 그대로 쓸 수 없다.

**형식증명 (Lean 4)** 세 평형식의 오류를 판별하는 반례와 보정 조건, 활성형 근의 제약식과 단조함수 근의 유일성을 증명했다.

**수치·기호 검증 (SymPy)** 치료 유무별 평형 소거, 비활성 분기의 반례와 지연 특성행렬식을 확인했다.

**남은 필수 분기** 산소 확산·시간 의존적 치료를 포함한 공간 반응, 임계점의 비선형 안정성 및 종양 제어 확률.
