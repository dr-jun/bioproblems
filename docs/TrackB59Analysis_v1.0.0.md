# BioProblems Track B 59 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 조혈줄기세포의 경쟁과 고령기에 우세해지는 클론 · [clonal-dynamics-haematopoiesis-across-4158602204786y](https://bioproblems.org/api/problems/clonal-dynamics-haematopoiesis-across-4158602204786y)

**부분 해결** · [원문](https://doi.org/10.1038/s41586-022-04786-y) · PMC9177428, Supplementary Information pp. 14–15, rsimpop birth–death rates and logistic law · 인용 442 · RCR 25.47

**등록 수리 명제**  Age-related change in human haematopoiesis causes reduced regenerative capacity1, cytopenias2, immune dysfunction3 and increased risk of blood cancer4-6, but the reason for such abrupt functional decline after 70 years of age remains unclear.

**등록 질문**  Age-related change in human haematopoiesis causes reduced regenerative capacity1, cytopenias2, immune dysfunction3 and increased risk of blood cancer4-6, but the reason for such abrupt functional decline after 70 years of age remains unclear.

**고정한 식**  β=α(1+∑ fᵢsᵢ), fᵢ′=αfᵢ(sᵢ−∑ fⱼsⱼ) | S(Δ)=exp(Δαs)−1

여러 조혈줄기세포 계통이 함께 경쟁할 때 우세 계통의 빈도와 전환 시간을 구했다. 모형만으로 70세라는 공통 경계가 정해지지는 않는다.

**형식증명 (Lean 4)**  정규화한 계통 빈도의 미분법, 일 단위 성장인자의 365일 누적, 단일 계통 속도 상한과 등호 조건을 증명했다. [명제](../lean/BioProblems/Statements/BloodCloneSelection.lean) · [증명](../lean/BioProblems/Proofs/BloodCloneSelection.lean)

**수치·기호 검증 (SymPy)**  서로 경쟁하는 세 계통의 해를 직접 미분하고 공통 성장률 이동의 불변성과 시간 단위를 검사했다. [검증 코드](../certificates/clonal-dynamics-haematopoiesis-across-4158602204786y/verify.py) · [인증서](../certificates/clonal-dynamics-haematopoiesis-across-4158602204786y/certificate.json)

**별도 수학 논증**

보충자료의 공통 사망률을 쓰고 새 돌연변이가 유입되지 않는 구간을 보자. 각 계통의 개수 nᵢ에는 같은 사망항 −βnᵢ가 작용한다. 합으로 나누면 사망률이 소거되므로 성장기와 수용량 도달 후 모두 fᵢ(t)=wᵢ/∑wⱼ, wᵢ=fᵢ(0)exp(αsᵢt)이다. 양의 분모와 다항식 벡터장의 유일성으로 이 해는 전 구간에 적용된다. 빈도 0인 계통은 계속 없고 동률 계통의 비는 유지된다. 장기에는 처음부터 존재한 최고 성장률 계통끼리 초기 비율대로 남는다.

배경과 한 계통만 있고 0<f₀<1이면 목표 빈도 u의 도달 시점은 log[u(1−f₀)/(f₀(1−u))]/(αs)이다. αs=0이면 상수이고 계산값이 음수이면 미래에 도달하지 않는다. 최대 상승 속도는 αs/4이며 빈도가 1/2일 때만 달성한다. 0과 1은 내부에서 유한 시간에 도달하지 않는다. 공통 성장률의 이동은 관측 비율을 바꾸지 않으며 발현 시점의 이동도 초기 오즈 조정으로 상쇄된다.

**오식 감사**  보충자료 p. 14는 α를 일당으로 소개하고 exp(αs)−1을 연간이라고 부른다. 일당 α를 그대로 쓰면 예컨대 αs=1/365에서 하루와 365일 증가율은 각각 exp(1/365)−1, exp(1)−1이다. 연 단위로 바꾼 α에는 인쇄식이 맞는다. 시뮬레이터 내부 단위를 추정하지 않았다.

**문제 분해 (로드맵)**  확률적 계통 소실과 새 변이 유입, 계통 다양성이 실제 기능 저하로 이어지는 경로는 남는다.

원문 파일 SHA-256  `1d8f4a14fec35104ddea6b8a0b2c193a8851e7d7d5cb778937573909a072a1d8`

## 모낭과 표피의 동일색 계통이 우연히 만날 확률 · [dynamics-lgr6-progenitor-hair-temcr201509013](https://bioproblems.org/api/problems/dynamics-lgr6-progenitor-hair-temcr201509013)

**부분 해결** · [원문](https://doi.org/10.1016/j.stemcr.2015.09.013) · PMC4649262, Fig. 2E and Supplemental Experimental Procedures, Simulation strategy for IFE–PSU color correlation · 인용 90 · RCR 2.54

**등록 수리 명제**  The dynamics and interactions between stem cell pools in the hair follicle (HF), sebaceous gland (SG), and interfollicular epidermis (IFE) of murine skin are still poorly understood.

**등록 질문**  The dynamics and interactions between stem cell pools in the hair follicle (HF), sebaceous gland (SG), and interfollicular epidermis (IFE) of murine skin are still poorly understood.

**고정한 식**  N∼Poisson(μ), Λ∼Gamma(L/r,r), C|Λ∼Poisson(Λ) | H(p)=exp{μ[(1+rp)^(−L/r)−1]}

표피 세포와 주변 모낭이 독립이어도 색이 같은 빈도를 모의실험 없이 계산하는 식을 얻었다.

**형식증명 (Lean 4)**  세 범주의 비음성과 총합, 주변 단위 수가 양의 평균을 가질 때의 역변환, 실제 공유 계통을 가정한 혼합 비율의 유일성을 증명했다. [명제](../lean/BioProblems/Statements/FollicleColourNull.lean) · [증명](../lean/BioProblems/Proofs/FollicleColourNull.lean)

**수치·기호 검증 (SymPy)**  한 모낭 단위 및 이웃 전체의 평균·분산, 세 범주 합, 과산포가 없는 극한을 확인했다. [검증 코드](../certificates/dynamics-lgr6-progenitor-hair-temcr201509013/verify.py) · [인증서](../certificates/dynamics-lgr6-progenitor-hair-temcr201509013/certificate.json)

**별도 수학 논증**

표피 계통의 색 c를 고정하고 주변 모낭피지샘 단위(PSU)에서 한 계통이 같은 색일 확률을 p라 두자. 주어진 Λ에서 같은 색이 한 번도 안 나올 확률은 exp(−Λp)이다. 감마 밀도에 적분하면 (1+rp)^(−L/r), 다시 독립인 N개에 곱하고 푸아송 분포로 평균하면 H(p)가 된다. 따라서 같은 색 있음, 다른 색만 있음, 주변 표지 없음은 1−H(p), H(p)−H(1), H(1)이다. 표피 색 빈도로 가중한다. 한 피지샘과 한 협부만 비교하면 바깥쪽 푸아송 평균 없이 단일 단위의 식을 쓴다. μ 또는 L이 0이면 모두 단독이다. r→0에서는 H(p)=exp{μ[exp(−Lp)−1]}이다.

독립 기준값 b가 1 미만이고 진짜 공유계통이 항상 같은 색으로 잡히는 별도 혼합모형에서는 관측률 y에 대응하는 공유 비율은 (y−b)/(1−b)이고 b≤y≤1일 때에만 가능하다. 표지 누락이 있으면 공유율과 검출률의 곱만 관측될 수 있다. 이 혼합 가정은 논문이 실측한 수치가 아니다.

**오식 감사**  보충자료가 σ로 적은 분산은 채택한 모수에서 L(1+r)이다. 저자도 관측 분산 rL보다 크다는 점을 명시했다. 오식으로 세지 않았다.

**문제 분해 (로드맵)**  관측 누락과 공간 의존성을 보정한 실제 표피·피지샘·모낭 간 이동과 장기 분화율의 결정이 남는다.

원문 파일 SHA-256  `acfab54d3dcc527889311a7c02f761a675b953ca005b5184cade7405803efae9`

## 유방암 줄기세포가 일정한 수로 유지되는 조건 · [nonlinear-growth-kinetics-breast-cancer-01038srep02473](https://bioproblems.org/api/problems/nonlinear-growth-kinetics-breast-cancer-01038srep02473)

**부분 해결** · [원문](https://doi.org/10.1038/srep02473) · PMC3747506, Eqs. 1–3, Fig. 1c, Results paragraph on the steady-state plateau · 인용 30 · RCR 0.70

**등록 수리 명제**  Cancer stem cells (CSCs) have been identified in primary breast cancer tissues and cell lines. In this paper, we present a mathematical model to explore the growth kinetics of CSC population both in vitro and in vivo.

**등록 질문**  The model predictions can help us explain a few long-standing questions in the field of cancer stem cell research, and can be potentially used to predict the efficicacy of anti-cancer therapy.

**고정한 식**  gᵢ=(pᵢ−qᵢ)νᵢ−dᵢ, bᵢ=(1−pᵢ+qᵢ)νᵢ | x₀′=g₀x₀, x₁′=b₀x₀+g₁x₁, x₂′=b₁x₁−d₂x₂

정상상태에 대한 본문 부등호가 거꾸로임을 보였다. 양의 줄기세포에서 계속 유입되면 전구세포 자체의 순성장률은 음수여야 한다.

**형식증명 (Lean 4)**  세 구획의 평형 필요충분조건, 인쇄 부등식에 대한 양의 반례와 그 부호에서 전구세포가 실제로 증가함을 증명했다. [명제](../lean/BioProblems/Statements/BreastStemPlateau.lean) · [증명](../lean/BioProblems/Proofs/BreastStemPlateau.lean)

**수치·기호 검증 (SymPy)**  구획 행렬로 두 경우를 대조하고 지연 피드백을 넣은 평형 다항식과 곡률을 확인했다. [검증 코드](../certificates/nonlinear-growth-kinetics-breast-cancer-01038srep02473/verify.py) · [인증서](../certificates/nonlinear-growth-kinetics-breast-cancer-01038srep02473/certificate.json)

**별도 수학 논증**

Eq. 1에서 모든 구획이 양수이고 b₀,b₁,d₂>0이면 정확히 g₀=0, g₁<0, x₁=−b₀x₀/g₁, x₂=b₁x₁/d₂이다. 이때 x₀는 상수이고 x₁은 지수적으로 평형에 간다. 마지막 선형 방정식의 과도항은 두 지수의 선형결합이며 g₁=−d₂면 t exp(−d₂t)가 추가되어 여전히 사라진다. g₁=0이면 양의 공급 때 선형 증가한다. 공급이 0이면 g₁x₁=0만 남고 d₂=0이면 b₁x₁=0이 필요하다. x₀=0인 경계는 별도 불변면이다.

Eqs. 2–3을 함께 적용한 상수해에서 z=x₂², A=ν₀p₀, B=ν₀q₀, c=γ₁⁰, e=γ₂⁰, b=β₀라 두면 A(1+ez)−B(1+cz)−d₀(1+bz)(1+cz)(1+ez)=0이다. 양의 계수에서는 이차도함수가 음수여서 양의 후보는 최대 둘이다. 각 후보마다 유효계수로 g₁<0, b₀b₁>0를 검사하고 x₁=d₂√z/b₁, x₀=−g₁x₁/b₀로 복원한다. 이 대입은 시간지연에 대한 안정성을 보장하지 않는다.

**오식 감사**  Fig. 1c 설명의 d₁<(p₁−q₁)ν₁를 양의 공급이 있는 정상상태에서는 >로 고친다. p₀=p₁=1/2, q₀=q₁=1/4, ν₀=ν₁=1, d=(1/4,1/2,1)에서 (4,12,9)는 평형이다. d₁을 1/8로 바꾸면 x₁′>0이다.

**문제 분해 (로드맵)**  시간지연이 있는 전체 궤적, 이식·종양구 실험의 회복과 치료 결과를 함께 설명하는 등록 목표가 남는다.

원문 파일 SHA-256  `a1f0468e5013060d2274c889cb9d2e15ea9137b407e7a3ff217f0967ad5b52c6`

## 상처가 아물 때 세포 이동과 클론 합침을 구분할 수 있는 조건 · [defining-stem-dynamics-migration-038ncomms14684](https://bioproblems.org/api/problems/defining-stem-dynamics-migration-038ncomms14684)

**완전 증명** · [원문](https://doi.org/10.1038/ncomms14684) · PMC5339881, Supplementary Note 1 Eqs. 1–3, 13–24 and Supplementary Fig. 2 · 인용 307 · RCR 10.0 (기등록)

**등록 수리 명제**  For the hierarchical stem-progenitor birth-death-immigration master equation (Aragona, Rulands, Simons & Blanpain 2017, Supplementary Note 1 Eqs. 13–24): (1) prove the exact first-moment ODE dm/dt = α + (λ₁ - λ₃) m, m(0) = 0 yielding m(t) = α(e^{(λ₁-λ₃)t} - 1)/(λ₁ - λ₃) and balanced linear scaling m(t) = α t when λ₁ = λ₃ = λ; (2) derive and verify the exact corrected negative binomial solution with dimensionless shape r = α/λ₁ and parameter b_t = λ₁(e^{(λ₁-λ₃)t} - 1)/(λ₁ e^{(λ₁-λ₃)t} - λ₃) ∈ [0, 1) (balanced limit λt/(1 + λt)), prove its exact Riccati ODE db_t/dt = (1 - b_t)(λ₁ - λ₃ b_t) and mean identity (α/λ₁) b_t/(1 - b_t) = m(t), and formally disprove the printed Eq. (19)–(20) erratum (which omits λ₁, turns strictly negative at λ₁=1.4, λ₃=1.3 d⁻¹, t=1 near the paper's MLE λ=1.3 d⁻¹, and violates Eq. 21 whenever λ₁ ≠ 1); (3) prove balanced quadratic variance Var(n_B(t)) = α t (1 + λ t), super-Poissonian Fano factor 1 + λ t > 1 (enabling MLE separation of λ from α), and strict Lrig1 Poisson-burst slope amplification μ/(1 - e^{-μ}) > 1 (Eq. 23).

**등록 질문**  How coupled spatial migration in the non-proliferative leading edge, clone merger bias at high induction density, and inflammatory signaling quantitatively couple to stem-progenitor division kinetics in 2D re-epithelialization remains open.

**고정한 식**  g(d)=ρc exp(−ρc d), Gc=1−exp(−ρc w) | B=(1−∑rᵢ²)(1−exp(−ρtot w))

논문의 관측만으로 2차원 상처의 이동·증식·염증 결합률은 유일하게 정해지지 않는다. 같은 관측 분포를 주는 서로 다른 동역학을 구성하고 고밀도 병합 보정식을 구했다.

**형식증명 (Lean 4)**  기존 평균·분산·음이항 해 검증에 더해 인쇄된 병합 확률의 부호 반례와 보정 범위, 신호 및 숨은 두 사건의 관측 불변성을 증명했다. [명제](../lean/BioProblems/Statements/WoundColourGeometry.lean) · [증명](../lean/BioProblems/Proofs/WoundColourGeometry.lean)

**수치·기호 검증 (SymPy)**  간격 밀도를 직접 적분하고 보정식의 희박 극한과 동일한 관측 전이율을 대조했다. [검증 코드](../certificates/defining-stem-dynamics-migration-038ncomms14684/verify.py) · [인증서](../certificates/defining-stem-dynamics-migration-038ncomms14684/certificate.json)

**별도 수학 논증**

보충자료의 균일 독립 줄무늬 모형에서 한 방향 이웃 간격분포를 적분하면 Gc=1−exp(−ρc w)이다. 서로 다른 색인 최근접 쌍이 거리 w 이내일 확률 B는 독립 표지 가정 아래 D(1−exp(−ρtot w)), D=1−∑rᵢ²이다. D>0, B<D일 때 Gc=1−(1−B/D)^rc이다. B=0의 기울기가 Eq. 3이고 B→D이면 양의 색 비율에 대해 1에 접근한다. D=0이면 B로 밀도를 추정할 수 없다. 이 식의 B는 이웃 쌍 사건이다. 세 개 이상 합쳐진 최종 물체에서 이색 물체가 차지하는 비율에 그대로 대입할 수 없다.

식별성 반례. 임의의 유한 2차원 격자에서 상처 경계의 세포는 인접 위치로만 이동하고, 증식 구역에는 원문의 이입·분열·분화 전이를 둔다. 세포가 위치와 색을 보유하므로 연결된 동일색 물체의 병합 판독도 정해진다. 기준 모형에서 위치 i의 증식 강도는 aᵢ(t)+gᵢIᵢ(t)로 놓고 경계에서는 0으로 둔다. 관측 신호가 같더라도 (aᵢ−hᵢIᵢ,gᵢ+hᵢ)는 다른 결합 기울기와 같은 총 강도를 준다. 양의 내점에서 작은 hᵢ를 택한다. 신호가 일정한 예에서는 두 기저율도 상수로 둘 수 있다. 같은 총 전이율은 같은 대기시간과 목적지 법칙을 주므로 세포별 경로 전체, 모든 시점의 색·위치 및 합친 결과의 법칙까지 같다. 동일색 세포의 보이지 않는 교환을 임의의 양의 비율로 추가해도 표지 위치 집합과 증식 계수는 변하지 않는다. 교환은 같은 상태의 두 세포 사이에서만 허용하고 후속률은 위치와 관측 상태에 의존하도록 택한다. 따라서 개별 세포의 이동량과 숨은 선조도 정해지지 않는다.

더욱이 유한 시점 자료만 있으면 총 이동률과 분열률 자체도 일반적으로 정해지지 않는다. 측정·처치 경계 사이 한 구간 내부에 지지되는 매끄러운 범프 b를 골라 u(t)=t+δb(t), u′>0로 둔다. 모든 전이율을 u′(t)Q(u(t))로 바꾼 과정은 원과정 X(u(t))와 같으므로 모든 측정 시점의 결합법칙이 동일하다. 구역과 무증식 제약은 보존된다. 이 예는 식별성에 대한 부정적 해답이며 원문의 비공간 상수율 하위모형의 추정치를 바꾸지 않는다. 추가 개입으로 조건을 바꾸는 일은 독립적인 후속 연구다.

**오식 감사**  보충자료 Eq. 1 직전의 1−exp(+ρc w)는 양의 밀도와 폭에서 음수다. 지수를 음으로 고치면 Eq. 1의 근사와 일치한다. 별도로 기등록 Eq. 19–20의 음이항 보정 증명을 보존했다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `1d41143c2855e67362579c918c173c50b217e3837ec973670ffa6ba67deb2355`

## 신호가 늦게 전달되는 모낭에서 성장 주기가 맞춰지는 조건 · [mouse-hair-cycle-expression-dynamics-nalpcbi1003914](https://bioproblems.org/api/problems/mouse-hair-cycle-expression-dynamics-nalpcbi1003914)

**완전 증명** · [원문](https://doi.org/10.1371/journal.pcbi.1003914) · PMC4222602, Eqs. 2–3 and 12, Limitations, sparse delayed extension in registered question · 인용 9 · RCR 0.3 (기등록)

**등록 수리 명제**  For the Ott–Antonsen two-population positive/negative coupled hair-cycle oscillator ODE (Tasseff et al. 2014, Eqs. 3 & 12) restricted to the out-of-phase real manifold z^{(+)} = r_+ ∈ (0, 1), z^{(-)} = -r_- ∈ (-1, 0) with q = 1 - p and global order parameter R = p r_+ - (1 - p) r_-: (1) prove unique steady-state parameter inversion Q = r_-(1 - r_+^2)/(r_+(1 - r_-^2)) > 0 and γ = R(1 - r_+^2)/(2 r_+) whenever R ≠ 0, yielding the exact physical realizability criterion γ > 0 ↔ p r_+ > (1 - p) r_- ↔ p > r_-/(r_+ + r_-) — rigorously proving why assigning the smaller Cluster 1 (p = 1452/3988) positive coupling yields unrealizable γ < 0 while assigning the larger Cluster 2 (p = 2536/3988) positive coupling yields γ > 0; (2) prove the exact incoherent-state (0, 0) Jacobian characteristic polynomial (λ + 2γ)(λ - [(1 + Q) p - (Q + 2γ)]), exact destabilization threshold p > p_c := (Q + 2γ)/(1 + Q), and equilibrium factorization p - p_c = [p r_+^3(1 - r_-^2) - (1 - p) r_-^3(1 - r_+^2)] / ((r_+ + r_-)(1 - r_+ r_-)); (3) prove via exact HasDerivAt Jacobian entries that every physically realizable out-of-phase equilibrium has unconditionally negative trace tr(J) = -R[(1 - r_+^2 r_-^2) + r_+^2(1 - r_-^2) + r_-^2(1 - r_+^2)] / (r_+(1 - r_-^2)) < 0 and exact determinant det(J) = 2(1 - r_+^2) R [p r_+^3(1 + r_-^2) - (1 - p) r_-^3(1 + r_+^2)] / (r_+^2(1 - r_-^2)), proving local asymptotic stability automatically whenever r_- ≤ r_+ and R > 0, and audit the paper's prose relation K^{(+)} = -Q K^{(-)} (Pages 3 & 16) against Eq. (3)/(12)'s Ott–Antonsen ratio K^{(-)}/K^{(+)} = -Q (agreeing iff Q = 1, i.e., r_+ = r_-).

**등록 질문**  Extending the all-to-all Lorentzian Ott–Antonsen mean-field hair-cycle reduction to sparse, spatially localized mesenchymal–epithelial hair-follicle signaling graphs with non-Lorentzian intrinsic frequency distributions and time-delayed BMP/Wnt feedback remains open.

**고정한 식**  θᵢ′=ωᵢ+∑ⱼ Kᵢaᵢⱼ sin(θⱼ(t−τᵢⱼ)−θᵢ(t)) | Ω=ωᵢ+∑ⱼ Kᵢaᵢⱼ sin(δⱼ−δᵢ−Ωτᵢⱼ)

유한 국소 그래프에서 모든 초기 이력으로부터 한 동기 상태가 전역 점근 안정해지는 것은 불가능하다. 모낭 간 위상차를 한 바퀴 돌린 초기조건은 어느 유한 시점에도 한 방향으로 전부 모이지 않는다.

**형식증명 (Lean 4)**  위상차를 실수로 풀었을 때 한 바퀴 차이가 보존되는 연속 함수족에 중간값 정리를 적용해 반대 방향의 존재와 균일 포획 불가능성을 증명했다. 두 주파수 집단의 이차 모멘트 차도 확인했다. [명제](../lean/BioProblems/Statements/DelayedHairGraph.lean) · [증명](../lean/BioProblems/Proofs/DelayedHairGraph.lean)

**수치·기호 검증 (SymPy)**  두 지연 노드의 특성식, 영 고유값과 그 미분, 혼합 모멘트의 차이와 주기적 이동의 예를 검산했다. [검증 코드](../certificates/mouse-hair-cycle-expression-dynamics-nalpcbi1003914/verify.py) · [인증서](../certificates/mouse-hair-cycle-expression-dynamics-nalpcbi1003914/certificate.json)

**별도 수학 논증**

원문의 Eq. 2 평균장을 각 노드의 국소 이웃 합으로 바꾸고 각 입력에 고정된 유한 비음수 지연을 부여했다. 양·음 결합을 유지하며 BMP와 Wnt 경로가 복수이면 각 항을 따로 더한다. 이 확장은 논문 관측식이 아니다. 각 군의 균일 전결합과 지연 0에서 원래 위상식으로 돌아간다. ωᵢ는 임의의 실수이며 이산 분포도 허용한다. 무한계의 로렌츠 분포 가정 없이 유한 그래프를 정확히 닫는 방법은 zᵢ=exp(iθᵢ), Hᵢ=∑Kᵢaᵢⱼzⱼ(t−τᵢⱼ)로 놓고 zᵢ′=iωᵢzᵢ+(Hᵢ−conj(Hᵢ)zᵢ²)/2를 쓰는 것이다. 단위원은 불변이고 군 평균의 제곱을 개별 제곱의 평균으로 대체하지 않는다. 위의 Ω 식이 모든 정점에서 성립할 때 그리고 그때만 θᵢ=Ωt+δᵢ가 존재한다.

전역 점근 안정은 공통 회전을 제외하고 하나의 주어진 위상차 배열이 안정하며 모든 연속 초기 이력을 끌어당긴다는 의미다. 정점이 둘 이상이면 첫 정점의 초기 이력에만 2πs를 더한 연속족(0≤s≤1)을 잡는다. 각 결합은 주기적이고 전역 Lipschitz이므로 단계별 유일해가 모든 유한 시간에 이력에 연속으로 의존한다. 0 지연 항은 통상 미분방정식 항으로 포함한다. s=1의 실수 해와 s=0의 실수 해는 첫 정점에서만 정확히 2π 차이 난다. 따라서 시각 t의 첫째와 둘째 위상차 fₜ(s)는 fₜ(1)=fₜ(0)+2π를 만족한다. 각 시각마다 처음과 정확히 반대인 위상차도 실현된다.

한편 점근 안정이면 상대 위상차가 목표에서 π/6 안에 머물게 하는 안정 근방이 있다. 모든 초기조건이 끌려가면 각각 유한 시간에 이 근방에 들어가고 연속성 때문에 주변 이력도 같은 시각에 들어간다. 초기족은 콤팩트하므로 유한 부분덮개의 진입 시간 중 최댓값 뒤에는 모든 상대각이 길이 π/3인 호 안에 있어야 한다. 반대 방향 쌍과 모순이다. 같은 논증은 원형 변수에 주기적인 연속 지연 피드백으로 유일해가 존재하는 경우에도 성립한다. 정점 하나면 상대각 조건은 공허하며 두 군의 모낭 문제에서 제외된다. 이 결론은 부분 동조, 거의 모든 이력의 수렴이나 관측된 두 군의 국소 안정과 양립한다. 그들은 전역 점근 안정과 구별된다.

**오식 감사**  기존 논문의 Q와 역수 표기 차이를 보존했다. 위상식의 음의 결합과 질서변수의 부호를 혼동하지 않았다. 기존 특성식의 임계 등호에서는 선형 중립만을 읽었다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `558f3276ceff570bb76ed50fa1bee905949d1dbf3e525f6084e8658590c361b5`

## 불규칙한 상피에서 세포 방향의 소용돌이가 사라지고 다시 생기는 조건 · [reduced-based-phase-model-41598017176118](https://bioproblems.org/api/problems/reduced-based-phase-model-41598017176118)

**완전 증명** · [원문](https://doi.org/10.1038/s41598-017-17611-8) · PMC5727141, Eqs. 26–28 and 43–53, Fig. 8, finite Voronoi phase dynamics · 인용 5 · RCR 0.2 (기등록)

**등록 수리 명제**  For the Sugimura–Kori (2017) planar cell polarity phase-reduction model (Eqs. 4, 14, 23–28, 31–37): (1) prove for 0 < D0 < 1 that the Ginzburg–Landau standing-wave profile X^S(θ) = √(1 - D0)(cos θ, sin θ) solves F(X^S) + D0 ∂²X^S/∂θ² = 0 via exact second HasDerivAt, that Y0 = (-dU^S/dθ, -dV^S/dθ) and adjoint Z0 = (1/(2π√(1-D0)))(sin θ, -cos θ) satisfy exact pointwise biorthogonality Z0·Y0 = 1/(2π) (⟨Z0, Y0⟩ = 1), and that the reduced phase-coupling coefficients a(d) = b(d) = sin(d)/(4π) and c(d) = d/(4π) satisfy strict anisotropic dominance 0 < a(d) = b(d) < c(d) for all contact angles d ∈ (0, π), ensuring stability conditions ε(a+b) > 0 and ε(b+c) > 0 for all ε > 0; (2) prove the exact two-cell sum/difference reduction (ξ = φ1+φ2, ζ = φ1-φ2, Eqs. 31–32), exact linearization eigenvalues at φ* ∈ {0, π, ±π/2} (Eqs. 33–35, including the exact neutral shear mode -2ε(a-b) = 0 at φ* = ±π/2 whenever a = b), and existence of the exact global gradient-flow Lyapunov potential V2(φ1, φ2) with ∂V2/∂φi = -φ̇i (ruling out limit cycles); (3) prove exact bulk symmetry cancellation ∑ e^{i 2 η_k} = 0 (R_i = 0, Eq. 37) for regular square (n = 4) and hexagonal (n = 6) interior cells, contrasted with exact boundary-parallel net alignment (∑ cos(2η_k), ∑ sin(2η_k)) = (1, 0) (R_i = b+c, η̄_i = 0) on flat horizontal tissue boundaries.

**등록 질문**  Determining sharp topological defect (vortex/swirl) annihilation thresholds and critical noise intensities ν_m for global polarity order in irregular Voronoi epithelial packings under Eq. (44) remains open.

**고정한 식**  ν=∑νₘ∫Zₘ²=(ν₁+ν₂)/(4π(1−D₀)) [GLE] | dφ=Fdt+√ν dW

유한한 불규칙 상피에서 잡음이 조금이라도 투영되면 소용돌이가 없는 배열과 있는 배열을 모두 반복 방문한다. 영구 소멸이나 완전 정렬을 가르는 양의 임계값은 없다.

**형식증명 (Lean 4)**  두 성분의 유효 잡음이 양수가 되는 필요충분조건, 작은 이동이 목표 구역에 들어가는 조건과 미도달 확률의 기하 상계를 증명했다. [명제](../lean/BioProblems/Statements/PolarityDefectReturn.lean) · [증명](../lean/BioProblems/Proofs/PolarityDefectReturn.lean)

**수치·기호 검증 (SymPy)**  위상 응답의 제곱 적분, 서로 대칭인 간선의 기울기 및 정상 확률 전류 0을 계산했다. [검증 코드](../certificates/reduced-based-phase-model-41598017176118/verify.py) · [인증서](../certificates/reduced-based-phase-model-41598017176118/certificate.json)

**별도 수학 논증**

Eq. 44의 유한 N개 세포를 고정한다. 신호가 없거나 유계이고 위상에 대해 매끄러우면 각 좌표의 드리프트는 M으로 균일하게 제한된다. Eq. 47의 투영 잡음 ν는 각 νₘ과 응답의 제곱 적분이 모두 비음수이므로 적어도 한 활성 성분에 양의 세기가 있을 때만 양수이다. GLE에서는 위 식으로 단순화된다. 다음 논증은 불규칙한 접촉에서 상호작용이 비대칭이어도 성립한다.

최대 좌표 반경 r<π인 임의의 목표 상자를 잡고 h>0, Mh≤r/2로 둔다. 매 h마다 시작점에서 중심까지 각 좌표의 가장 짧은 변위는 절댓값 π 이하이다. 분산 νh인 독립 가우스 증가량이 그 변위의 r/2 이내에 들면 드리프트가 어느 쪽으로 작용하든 상자에 들어간다. 이 조건부 확률은 p=[r exp(−(π+r/2)²/(2νh))/√(2πνh)]^N 이상이다. 따라서 n번까지 미방문 확률은 (1−p)^n 이하이고 첫 방문 평균은 h/p 이하이다. 어느 시각 이후에도 같은 논증이 적용되어 무한히 반복 방문한다.

주각 차들을 더해 2π로 나눈 순환수가 결함 지표다. 모든 위상이 가까운 상자에는 결함이 없다. 길이 k≥3의 단순 순환에 순서대로 2πj/k를 배치하면 순환수 1이고, 나머지 정점은 인접한 서로 정반대인 쌍을 피하게 배치할 수 있다. 작은 상자에서도 순환수가 유지된다. 순환이 없는 그래프에서는 이 지표에 따른 결함은 처음부터 없다. N≥2이면 전체 질서변수의 크기도 1 부근과 0 부근을 모두 방문한다. 정확한 일치는 고정된 양의 시각에서 확률 0이다. 이는 유계 드리프트에서 유한 시간 경로법칙이 비퇴화 브라운 운동에 절대연속이라는 사실로 따른다. 따라서 양의 잡음에서 첫 소멸은 거의 확실하고 영구 소멸은 확률 0이다.

상수 신호의 대칭 기울기계는 Eq. 53의 정상 밀도가 양수이며 유한 토러스에서 유계 에너지의 지수 적분은 1/ν에 실해석적이다. 일반 자율 유한계도 균일 타원성과 연결성으로 정상 밀도가 유일하고 양수이다. 영 잡음에서는 초기 배열·외력이 중요하다. 허용된 Eq. 48의 세포별 사인 신호로 임의의 목표 배열에서 각 드리프트와 반대인 값을 주면 결함 배열과 정렬 배열을 각각 정지시킬 수 있다. 외력이 없어도 위상 정렬을 초기값으로 두거나 다른 배열을 택할 수 있으므로 잡음만으로 결정되는 양의 전이 경계가 없다. 특정 관측 시간과 허용 오차를 지정한 통계적 컷오프나 무한 격자 극한은 등록된 유한계의 영구 소멸과 별개다.

**오식 감사**  Eq. 47의 ν는 분산률이다. Eq. 53의 기울기 구조는 대칭 결합에만 적용했다. 임의의 불규칙 조직에 같은 에너지를 가정하지 않았다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `0cf74d77a9d1292cb9e3b58f03d9f3e575337ce21999cef510fa5e7d3deabaec`

