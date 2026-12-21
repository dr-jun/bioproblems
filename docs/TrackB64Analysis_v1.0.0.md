# BioProblems Track B 64 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 상피 세포의 접촉면이 같아도 세포 사멸률이 달라지는 조건 · [scale-biophysical-determinants-competi-7554elife61011](https://bioproblems.org/api/problems/scale-biophysical-determinants-competi-7554elife61011)

**부분 해결** · [원문](https://doi.org/10.7554/eLife.61011) · PMC8137148, Fig. 1 supplement 5, Fig. 6 and Methods on biochemical competition, n=3 · 인용 42 · RCR 2.03

**등록 수리 명제**  In contrast, the outcome and kinetics of biochemical competition is strongly influenced by local tissue organisation.

**등록 질문**  To date, cell competition has generally been characterised at the population scale, leaving the single-cell-level mechanisms of competition elusive.

**고정한 식**  pₐₚₒ(p)=pₘₐₓ·p³/(S³+p³) | 0≤p≤1

같은 평균 접촉면에서도 배치만 바꾸면 사멸률이 높아지거나 낮아진다. 평균만 알 때 가능한 사멸률의 상한과 하한을 구했다.

**형식증명 (Lean 4)**  평균이 같은 접촉분포에서 부호가 뒤집히는 두 예, 원점을 지나는 상한 직선과 하한의 접선 조건을 증명했다. [명제](../lean/BioProblems/Statements/ContactEnvelope.lean) · [증명](../lean/BioProblems/Proofs/ContactEnvelope.lean)

**수치·기호 검증 (SymPy)**  접촉 반응의 곡률, 두 접점과 하한 접점의 유일성, 평균 0.1과 0.8에서의 역전을 확인했다. [검증 코드](../certificates/scale-biophysical-determinants-competi-7554elife61011/verify.py) · [인증서](../certificates/scale-biophysical-determinants-competi-7554elife61011/certificate.json)

**별도 수학 논증**

a=S³>0, h(p)=p³/(a+p³)로 쓰고 같은 유형의 세포를 균등하게 뽑는 경우를 생각한다. 평균 m에서 E h(p)의 최댓값은 q=min(1,(2a)^(1/3))에 대해 m≤q이면 mh(q)/q이고, 이후에는 h(m)이다. h(p)/p의 도함수 부호는 2a−p³의 부호다. 따라서 원점과 q를 잇는 선은 첫 구간을 덮고 q<1일 때 그 이후는 접선이 일치하며 오목하다. Jensen 부등식이 상한을 주고, 0과 q의 혼합 또는 상수 m이 이를 달성한다.

최솟값은 a≥2이면 h(m)이다. a<2이면 a=r²(r²+2r+3)/(2r+1)을 만족하는 유일한 r∈(0,1)이 있고, m≤r에서는 h(m), 이후에는 (r,h(r))와 (1,h(1))을 잇는 직선이다. 우변은 0에서 2까지 증가하고 h″ 부호는 a−2p³의 부호다. 접점에서는 a−2r³=3r²(1−r²)/(2r+1)>0이다. 접선과 곡선의 차는 r에서 시작해 한 번 커진 뒤 1에서 0으로 돌아간다. 따라서 이 함수는 볼록 하계이며 r과 1의 혼합으로 달성한다. 모든 값에 pₘₐₓ를 곱하면 원 단위로 복원된다. 실제 유한 세포 수나 조직의 기하 제약에서는 혼합비가 달성되지 않을 수 있다.

**오식 감사**  식은 S가 반높이 위치이고 n=3이 지수임을 뜻한다. p가 1로 제한되면 pₘₐₓ는 일반적으로 달성되는 최댓값이 아니다.

**문제 분해 (로드맵)**  접촉면과 세포 수가 함께 변하는 공간 모형에서 클론 소멸시간과 장기 공존 확률을 구하는 문제는 남는다.

원문 파일 SHA-256  `8e5d2ca6aee32bfe99075ea37095b40fedf8182a62de5997a5739092a0c301d8`

## 암세포가 상피 상태에서 벗어날 때 전이 경로와 조기 신호 · [landscape-kinetic-path-quantify-critical-6jbpj202108043](https://bioproblems.org/api/problems/landscape-kinetic-path-quantify-critical-6jbpj202108043)

**부분 해결** · [원문](https://doi.org/10.1016/j.bpj.2021.08.043) · PMC8553640, Eqs. 1–3, 6–11 and the 16-component EMT network · 인용 32 · RCR 1.64

**등록 수리 명제**  Recently, the early warning theory has been used to anticipate critical transitions in EMT from mathematical modeling. However, the underlying mechanisms of EMT involving complex molecular networks remain to be clarified.

**등록 질문**  Especially, how to quantify the global stability and stochastic transition dynamics of EMT and what the underlying mechanism for early warning theory in EMT is remain to be fully clarified.

**고정한 식**  C′=AC+CAᵀ+2DI | L=‖ẋ−F‖²/(4D)+div F/2 | V=‖F‖²/(4D)+div F/2

같은 분포와 같은 분산을 가진 두 전이 모형도 시간 상관은 달라질 수 있다. 16개 유전자의 작용 계산에서 발산항이 중복되는 표기를 바로잡았다.

**형식증명 (Lean 4)**  16차원 선형장의 발산항 반례, 라그랑지안 전개와 에너지 공식, 회전항이 공분산 균형에서 소거되는 항등식을 증명했다. [명제](../lean/BioProblems/Statements/EmtPotentialTrace.lean) · [증명](../lean/BioProblems/Proofs/EmtPotentialTrace.lean)

**수치·기호 검증 (SymPy)**  르장드르 변환, 16배 중복, 정상 공분산과 시차 공분산의 초기 변화율을 확인했다. [검증 코드](../certificates/landscape-kinetic-path-quantify-critical-6jbpj202108043/verify.py) · [인증서](../certificates/landscape-kinetic-path-quantify-critical-6jbpj202108043/certificate.json)

**별도 수학 논증**

공간에 무관한 양의 등방 확산 D에서 식 6을 전개하면 발산은 한 번만 더한다. 식 11의 바깥 i 합 안에 전체 j 발산을 넣으면 N배가 된다. 예컨대 F(x)=−x, N=16, x=0에서 올바른 퍼텐셜은 −8이고 그 표기대로는 −128이다. 해밀토니안은 ‖ẋ‖²/(4D)−V이고 고정 에너지 E에서 속력은 2√(D(E+V))다. 호길이로 적분한 축약작용에는 √((E+V)/D)−F·접선/(2D)가 들어가며 원 시간 작용은 여기서 E 곱하기 소요시간을 뺀다. 시간 자체가 바뀌는 비교라면 상수로 버릴 수 없다.

A=−aI+gJ, a>0, J는 평면의 90도 회전으로 둔다. 식 2의 정상 공분산 C=(D/a)I는 g와 무관하고 정상 정규밀도도 같다. 그러나 지연 s의 공분산은 exp(As)C이며 첫 좌표 자기상관은 exp(−as)cos(gs)다. g=0과 g=π/s에서는 같은 안정도와 분산에도 부호가 다르다. 반대로 a와 D를 함께 배율 변경하면 분산은 같아도 완화시간은 달라진다. 16차원에는 남은 좌표를 동일하게 두어 포함할 수 있다.

**오식 감사**  식 11의 V는 각 좌표의 제곱항을 합하고 발산을 한 번 더해야 식 6–7과 일치한다. 공개 구현이 같은 오류를 갖는지는 판정하지 않았다.

**문제 분해 (로드맵)**  실제 비선형 16유전자 망의 모든 준안정 상태와 전이 경로에서 조기경보 지표가 언제 유효한지는 남는다.

원문 파일 SHA-256  `3d48b566bcb23ae76cc68868c5ed648d2399503e0269a5a175adf8a1c66dd057`

## 줄기세포에서 Nanog 발현 수준이 둘로 갈리는 경계 · [nanog-induced-intermediate-state-s1291801805523](https://bioproblems.org/api/problems/nanog-induced-intermediate-state-s1291801805523)

**부분 해결** · [원문](https://doi.org/10.1186/s12918-018-0552-3) · PMC6389130, five-node model, first three stochastic equations, Fig. 2 and Fig. S2 · 인용 27 · RCR 0.84

**등록 수리 명제**  Though the elements regulating cellular states have been identified, the underlying dynamic mechanisms and the significance of such cellular heterogeneity remain elusive.

**등록 질문**  Though the elements regulating cellular states have been identified, the underlying dynamic mechanisms and the significance of such cellular heterogeneity remain elusive.

**고정한 식**  τₚ(O−S)′=−dₒO+dₛS | N′=b+aN²/(K+N²)−dN

상위 신호를 정해 놓은 Nanog 방정식에서 낮은 발현과 높은 발현이 함께 안정한 조건, 두 평형이 합쳐지는 경계를 분류했다.

**형식증명 (Lean 4)**  평형 다항식의 동치와 비양수 근 배제, 접힘 경계의 소거식 및 세 평형이 있는 예의 인수분해를 증명했다. [명제](../lean/BioProblems/Statements/NanogFoldWindow.lean) · [증명](../lean/BioProblems/Proofs/NanogFoldWindow.lean)

**수치·기호 검증 (SymPy)**  판별식과 단순근 세 개, 이중근 및 삼중근을 주는 매개변수를 정확 산술로 확인했다. [검증 코드](../certificates/nanog-induced-intermediate-state-s1291801805523/verify.py) · [인증서](../certificates/nanog-induced-intermediate-state-s1291801805523/certificate.json)

**별도 수학 논증**

처음 두 생성항은 같은 입력을 공유한다. 분해율이 같으면 O−S는 지수적으로 감소하며 초기값이 같으면 계속 같다. 분해율이 다르면 평형에서 dₒO=dₛS다. 잡음을 끄고 O,S,M,E를 고정한 조건에서 b=β_Na_OS, K=K_Na_act²+S_Na_OS·OS, a는 두 억제 인수를 곱한 최대 자가활성률이다. b,d,K>0, a≥0이면 우변의 부호는 P(N)=dN³−(b+a)N²+dKN−bK의 반대다. 모든 실근은 양수이며 판별식이 양수일 때만 세 개의 서로 다른 평형이 있고 첫째·셋째가 안정하다. 음수면 하나로 수렴한다. 0이면 이중근은 한쪽에서만 안정하고 삼중근은 양측 안정이되 선형 완화율이 0이다.

P=P′=0은 dN³−dKN+2bK=0 및 a=(dN−b)(K+N²)/N²로 환원된다. 첫 식의 양의 최소점은 √(K/3)이라 b<d√K/(3√3)일 때만 두 양의 접힘점이 있고 등호에서 합쳐진다. 두 접힘의 a 값 사이가 세 평형 구간이다. b=0이면 N=0이 항상 평형이고 나머지는 dN²−aN+dK=0의 양근으로 결정한다. 예시 d=1,K=11,b=6/11,a=60/11은 1,2,3을 준다. 이는 원논문 추정치를 대체하지 않는 해석적 예다.

**오식 감사**  억제항을 분자에 임의로 더하지 않고 원래 곱을 유지했다. 고정 입력에서의 다중 평형과 잡음에 의한 이봉 분포는 별개다.

**문제 분해 (로드맵)**  다섯 변수의 동시 변화와 잡음 아래 중간 상태를 지나는 분화 및 역분화 확률은 남는다.

원문 파일 SHA-256  `9ffadd9254d70be7828bf4ca138edbf362fcf9ab151f9aa84f7183560d23da83`

## 신장암 전이 병변이 각각 자랄 때 가능한 최대 부피 · [computational-modelling-metastasis-dev-nalpcbi1004626](https://bioproblems.org/api/problems/computational-modelling-metastasis-dev-nalpcbi1004626)

**부분 해결** · [원문](https://doi.org/10.1371/journal.pcbi.1004626) · PMC4658171, Eqs. 1–3, Fig. 3 and Table 1, Gomp-Exp growth · 인용 20 · RCR 0.54

**등록 수리 명제**  Using a mathematical model that translates this assumption into equations, we challenged this theory against our data that included: 1) dynamics of primary tumour cells in the kidney and metastatic cells in the lungs, retrieved by green fluorescent protein tracking, and 2) magnetic resonance images (MRI) informing on the number and size of macroscopic lesion

**등록 질문**  The biology of the metastatic colonization process remains a poorly understood phenomenon.

**고정한 식**  g(V)=V min(λ,α−βlog V) | g(V₀)ρ(t,V₀)=μVₚ(t)^γ | M(t)=∫vρ(t,v)dv

주어진 시간에 한 세포에서 자랄 수 있는 최대 크기를 구했다. 5일과 논문의 속도 상한을 쓰면 0.022 mm³에 닿으려면 초기 세포가 최소 734개 필요하다.

**형식증명 (Lean 4)**  로그 성장률 상한, 5일 부피 상한에서의 정수 하계와 두 성장 구간의 접합식을 증명했다. [명제](../lean/BioProblems/Statements/RenalMetastasisClock.lean) · [증명](../lean/BioProblems/Proofs/RenalMetastasisClock.lean)

**수치·기호 검증 (SymPy)**  접합값과 미분식, 지수함수의 유리수 테일러 상계 및 동일 총량이 병변 수를 정하지 못하는 예를 확인했다. [검증 코드](../certificates/computational-modelling-metastasis-dev-nalpcbi1004626/verify.py) · [인증서](../certificates/computational-modelling-metastasis-dev-nalpcbi1004626/certificate.json)

**별도 수학 논증**

양의 부피에서 로그 부피 L은 L′=min(λ,α−βL)이다. λ,β>0에서 L₀≤(α−λ)/β이면 경계까지 L=L₀+λt이고 경계 이후 경과시간 s에는 L=(α−λexp(−βs))/β이다. 처음부터 경계 위이면 L=α/β+(L₀−α/β)exp(−βt)다. 따라서 어떤 부피 단위에서도 V(t)≤V₀exp(λt)다. λ=0.679/day이면 exp(5λ)<30이다. 한 세포가 10⁻⁶ mm³라는 원문의 근사를 고정하면 733개로도 0.022 mm³에 못 미친다. 734는 보수적 필요 하한이다. 정확한 최소 정수 하계는 ⌈22000 exp(−3.395)⌉이다. 이는 5일 가정에 대해서만 적용한다.

운반방정식의 약해는 시점 s에 유입된 μVₚ(s)^γ ds를 성장 흐름 G(t−s,V₀)으로 보낸 측도다. 시험함수에 대해 미분하면 수송항과 경계 유입을 회복한다. 따라서 관찰되는 총량은 ∫₀ᵗ μVₚ(s)^γ G(t−s,V₀)ds이고 검출 개수는 G가 검출 문턱을 넘는 s의 유입량 적분이다. V₀가 수용량 아래이면 크기 상한은 G(t,V₀)이고, 같은 총량을 하나와 두 병변으로 나누는 것은 일반적으로 가능하다. 논문의 α는 형광 단위이므로 mm³에 그대로 대입하지 않았다.

**오식 감사**  식 1–3의 부호는 일치한다. 고정 상한과 혼합효과 추정치의 평균을 구별했다. 논문 그림의 집단 평균만으로 단일 개체에서의 불가능성을 주장하지 않았다.

**문제 분해 (로드맵)**  공간적 병합과 시간에 따른 전파율 변화가 실제 관측과 어느 정도 양립하는지에 대한 전체 자료 비교는 남는다.

원문 파일 SHA-256  `613a5b77f04aca06683d72a9516862de1705331af579458eb20388005a37db3e`

## 종양에서 나온 단백질이 혈관으로 이동할 때의 질량 보존 · [simulation-protein-shedding-kinetics-04137cins35374](https://bioproblems.org/api/problems/simulation-protein-shedding-kinetics-04137cins35374)

**부분 해결** · [원문](https://doi.org/10.4137/CIN.S35374) · PMC4687979, protein steady-state equation after Eq. 5 and zero Neumann boundary · 인용 8 · RCR 0.23

**등록 수리 명제**  However, the biophysical processes that determine how proteins are shed from cancer cells or their microenvironment, diffuse through tissue, enter blood vasculature, and persist in circulation remain poorly understood.

**등록 질문**  However, the biophysical processes that determine how proteins are shed from cancer cells or their microenvironment, diffuse through tissue, enter blood vasculature, and persist in circulation remain poorly understood.

**고정한 식**  0=div(D∇P)+a(1−P)1Ω−b1ᵥ−dP | ∂ₙP=0

인쇄된 혈관 유입항이 일정량을 빼면 음의 단백질 농도가 생길 수 있다. 비음수 해에 필요한 조건과 농도에 비례해 제거하는 보정식의 범위를 구했다.

**형식증명 (Lean 4)**  인쇄식의 음수 반례, 균일한 조건에서의 정확한 평형, 비례 제거식의 수지와 0–1 경계를 증명했다. [명제](../lean/BioProblems/Statements/VesselSinkBalance.lean) · [증명](../lean/BioProblems/Proofs/VesselSinkBalance.lean)

**수치·기호 검증 (SymPy)**  두 식의 잔차, 음의 상수 해와 보정식에서 혈관 유입량이 증가하는 미분식을 확인했다. [검증 코드](../certificates/simulation-protein-shedding-kinetics-04137cins35374/verify.py) · [인증서](../certificates/simulation-protein-shedding-kinetics-04137cins35374/certificate.json)

**별도 수학 논증**

원문에서는 생산·순환·분해 상수의 위첨자 P가 단백질 종류다. 무유속 경계로 공간 적분하면 ∫(a1Ω+d)P=a|Ω|−b|V|이다. 따라서 비음수 해가 있으려면 a|Ω|≥b|V|다. 균일한 전 영역 생산 및 혈관 조건에서 a=1,b=2,d=1이면 P=−1/2만 가능하다. 더 일반적으로 D가 균일 양의 정부호이고 d>0인 유계 영역에서는 차이에 대한 에너지 적분으로 유일성이 성립한다. 이 반례는 식 자체의 허용 범위를 검토한 것이며 논문의 수치 시뮬레이션에서 음수였다고 말하지 않는다.

혈관 항을 b1ᵥP로 바꾸는 경우 연산자는 −div(D∇)+(a1Ω+b1ᵥ+d)다. 유계 비음수 계수와 d의 양의 하한에서 강제성이 있으므로 약해가 유일하게 존재한다. 음의 부분과 (P−1)₊를 시험함수로 쓰면 각각 0 이하 영역과 1 이상 영역의 초과분이 사라진다. b가 증가하면 두 해의 차이에 같은 비교원리를 적용해 P가 감소함을 얻는다. 전체 혈관 유입량은 a|Ω|−∫(a1Ω+d)P이므로 감소하지 않는다. 균일한 경우 ab/(a+b+d)로 직접 확인된다.

**오식 감사**  식 5 뒤 단백질 수지에서 순환항의 농도 인자가 없는 표기를 그대로 감사했다. 비례 제거는 물리적 대안이며 저자의 구현이나 의도라고 단정하지 않는다.

**문제 분해 (로드맵)**  시간에 따라 바뀌는 혈관망과 조직 내 방출, 실제 혈중 잔류시간의 결합은 남는다.

원문 파일 SHA-256  `7b07c779c1cb48489babf47dd7c88a9bf2dbcf990c66c736abe2306cdc5fd872`

## 전이 재발시간 분포에서 성장률과 전파율을 구분하는 조건 · [practical-identifiability-mechanistic-time-d-nalpcbi1010444](https://bioproblems.org/api/problems/practical-identifiability-mechanistic-time-d-nalpcbi1010444)

**부분 해결** · [원문](https://doi.org/10.1371/journal.pcbi.1010444) · PMC9451098, Eqs. 1, 2 and 10, TTR definition and Fig. 2 · 인용 5 · RCR 0.31

**등록 수리 명제**  They are classically analyzed using the Kaplan-Meier estimator or agnostic statistical models from survival analysis. Here we report on a method to extract more information from DMFS curves using a mathematical model of primary tumor growth and metastatic dissemination.

**등록 질문**  We studied the practical identifiability of these parameters and found that including the percentage of patients with metastasis at diagnosis was critical to ensure robust estimation.

**고정한 식**  K=10¹², β=α/log K | N(t)=(μ/α)G(αt) | B=log μ−log α

두 개의 진단 부피 집단에서 재발시간 전체 분포를 알면 성장과 전파의 로그정규 모수 네 개를 복원할 수 있다. 진단 시점과 무한 시간의 확률질량을 분리했다.

**형식증명 (Lean 4)**  지연시간이 0이 되는 필요충분조건, 검출 문턱 반례와 조건부 생존확률의 정규화, 두 집단을 이용한 선형 복원의 유일성을 증명했다. [명제](../lean/BioProblems/Statements/RelapseAtomRecovery.lean) · [증명](../lean/BioProblems/Proofs/RelapseAtomRecovery.lean)

**수치·기호 검증 (SymPy)**  성장곡선 시간 변환과 역함수, 두 집단 복원식 및 로그분산 분해를 대조했다. [검증 코드](../certificates/practical-identifiability-mechanistic-time-d-nalpcbi1010444/verify.py) · [인증서](../certificates/practical-identifiability-mechanistic-time-d-nalpcbi1010444/certificate.json)

**별도 수학 논증**

k=log K, g(s)=exp(k(1−exp(−s/k))), G(s)=∫₀ˢg(u)du로 두고 s≤0에서는 G=0으로 연장한다. 1<Vvis<Vdiag<K에서 v=g⁻¹(Vvis), d=g⁻¹(Vdiag), U=log α, B=log μ−U라 두면 0<v<d다. r=G⁻¹(exp(−B))가 처음으로 전이 개수가 1이 되는 무차원 시간이다. r>d이면 T=∞, r≤d이면 T=max(0,v+r−d)exp(−U)이다. 특히 r=d는 유한이고 r=d−v이면 0이다. Vdiag≤Vvis이면 d≤v라 0의 질량은 사라진다. 검출 수준이 K 이상이면 유한 검출이 불가능하다.

양의 분산 V=Var B를 가정하자. 무한 질량은 B<l=−log G(d), 0의 질량은 B≥h=−log G(d−v)에 해당한다. 두 누적확률의 표준정규 분위수 차로 √V=(h−l)/(z_h−z_l)를 구하고 m=E B=l−√V z_l을 얻는다. 조건부로 유한한 양수 T만 주어지면 이 질량 정보는 자동으로 주어지지 않는다.

같은 독립 로그정규 모수로 진단 부피만 다른 두 집단을 가정한다. a=E U, q=Var(U)/V이면 E(U|B)=a−q(B−m)이다. l<B<h에서 E(log T)−E log(v+G⁻¹(exp(−B))−d)=−a+q(E B−m)이며 여기의 세 기댓값은 이 구간 조건부다. 오른쪽 끝의 로그 특이점은 적분 가능하다. d가 커질 때 두 끝 l,h가 모두 엄격히 작아진다. 절단정규 조건부 분위수는 두 끝의 누적확률을 같은 비율로 보간한 다음 역함수를 적용하므로 조건부 평균도 엄격히 감소한다. 따라서 기울기 q와 절편 −a가 유일하다. 전파율 로그평균은 m+a, 두 분산은 qV,(1−q)V다. V=0인 경우 개별 지연은 결정론적이고 두 확률질량의 분위수 역산을 적용하지 않는다. 미재발과 0만 관측되면 시간척도의 공통 배율이 결정되지 않는다.

**오식 감사**  식 2의 무조건 생존함수는 S(0)=1−Pr(T=0)이다. 진단 당시 전이가 없는 집단에 조건을 걸어야 1이 된다. 기대 개수 1/2는 양수이나 최초 검출 문턱 1 미만이므로 식 10 앞의 >0과 ≥1 기준을 구별했다.

**문제 분해 (로드맵)**  유한 표본과 추적 중단 아래의 추정 오차 및 원논문의 실제 추정 안정성 비교는 남는다. 식별가능성 결과는 두 집단과 전체 분포를 가정한다.

원문 파일 SHA-256  `4f0fc408a8c7437e25495c57fe59bd2e0e55d0c1d0e213e88aac34a2ebee622d`

