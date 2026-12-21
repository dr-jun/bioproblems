# BioProblems Track B 58 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 외부 압력이 종양 구의 성장과 평형에 미치는 영향 · [stress-clamp-experiments-multicellular-11115814](https://bioproblems.org/api/problems/stress-clamp-experiments-multicellular-11115814)

**부분 해결** · [원문](https://arxiv.org/abs/1111.5814) · arXiv:1111.5814, growth and growth2, Figs Growth curves and Surface model · 인용 Crossref 238 (10.1103/PhysRevLett.107.188102)

**등록 수리 명제**  The precise role of the microenvironment on tumor growth is poorly understood.

**등록 질문**  The precise role of the microenvironment on tumor growth is poorly understood.

**고정한 식**  N′=kN+δkₛNₛ | V′=kV+(36π)^(1/3)δkₛλV^(2/3) | R′=kR/3+a, a=δkₛλ

종양 구의 크기가 멈추는 조건과 성장 기록에서 압력 효과를 구분할 수 있는 조건을 유도했다.

**형식증명 (Lean 4)**  양·음의 순성장률과 영인 경우의 해를 미분했다. 서로 다른 두 반지름과 성장 속도가 주어질 때 두 계수의 유일성, 얇은 껍질 근사의 오차 부호를 증명했다. [명제](../lean/BioProblems/Statements/SpheroidPressureProfile.lean) · [증명](../lean/BioProblems/Proofs/SpheroidPressureProfile.lean)

**수치·기호 검증 (SymPy)**  세 가지 부호에서 부피 방정식과 초기값을 복원하고 표면층 두께와 성장률의 곱 불변성을 검사했다. [검증 코드](../certificates/stress-clamp-experiments-multicellular-11115814/verify.py) · [인증서](../certificates/stress-clamp-experiments-multicellular-11115814/certificate.json)

**별도 수학 논증**

V=4πR³/3을 대입하고 R>λ에서 나누면 선형식이 된다. 압력이 고정된 구간에서 k≠0이면 R=(R₀+3a/k)exp(kt/3)−3a/k이고 k=0이면 R=R₀+at이다. 두 해의 차에 exp(−kt/3)를 곱하면 상수이므로 유일하다. k<0이고 a>0이면 R*=−3a/k로 수렴한다. R*>λ이면 이 구간을 떠나지 않는다. R*=λ이면 무한시간에 경계로 접근하고, R*<λ이면 유한시간에 λ에 닿는 즉시 큰 구 모형의 적용이 끝난다. k≥0, a≥0이면 두 계수가 0일 때만 정지한다. 압력 변경 시 새 초기값으로 이어 붙인다. 두 크기의 속도 자료는 k와 a를 정하지만 λ와 δkₛ는 별도 정보 없이는 분리되지 않는다.

**오식 감사**  표면적에 두께를 곱한 값은 실제 껍질 부피보다 4πλ²(3R−λ)/3만큼 크다. 이는 얇은 층 근사의 차이다.

**문제 분해 (로드맵)**  아주 작은 구와 큰 구 사이의 전이 및 압력별 분열·사멸·층 두께 변화를 실제 자료로 분리하는 문제가 남는다.

원문 파일 SHA-256  `6d47b14c47e43288b60e376f1899f958f02e85e6341342c44b76dec2a63cbc53`

## 유방암 세포의 이동 정확도·방향 지속성·속도 사이의 제약 · [physical-constraints-accuracy-persiste-190400088](https://bioproblems.org/api/problems/physical-constraints-accuracy-persiste-190400088)

**완전 증명** · [원문](https://arxiv.org/abs/1904.00088) · arXiv:1904.00088, CI1, CR1, BPRW3, CIapprox, CRapprox, Methods right boundary · 인용 Crossref 30 (10.1371/journal.pcbi.1006961)

**등록 수리 명제**  Chemotaxis is often characterized by the accuracy, persistence, and speed of cell motion, but whether any of these quantities is physically constrained by the others is poorly understood.

**등록 질문**  Chemotaxis is often characterized by the accuracy, persistence, and speed of cell motion, but whether any of these quantities is physically constrained by the others is poorly understood.

**고정한 식**  C=cos θ, D=|displacement|/distance | K=b cos θ+exp(p cos(θ−θ₀))/(2πI₀(p)) | CI=E[C], DP=E[D]

원고의 편향 지속 무작위 보행에서는 방향 정확도와 지속성에 공동 상한이 있다. 속도 척도는 독립이다. 궤적의 정의만으로는 같은 상한이 생기지 않는다.

**형식증명 (Lean 4)**  전이 밀도의 하한 판정, 방향 모멘트의 상한 보존, 임의 유한 가중 표본의 공동 부등식과 두 걸음으로 원하는 방향·지속성을 구현하는 벡터 항등식을 증명했다. [명제](../lean/BioProblems/Statements/ChemotaxisCone.lean) · [증명](../lean/BioProblems/Proofs/ChemotaxisCone.lean)

**수치·기호 검증 (SymPy)**  편향항의 질량·첫 조화 성분과 부등식의 인수분해, 유리수 좌표의 두 걸음 예를 검사했다. [검증 코드](../certificates/physical-constraints-accuracy-persiste-190400088/verify.py) · [인증서](../certificates/physical-constraints-accuracy-persiste-190400088/certificate.json)

**별도 수학 논증**

이 질문은 논문이 정의한 세 지표가 서로를 제약하는지 묻는다. 모든 움직임에 대한 기하학적 결론과 논문의 2차원 확률 모형 결론을 구분한다. 길이가 0인 경로나 순변위가 0인 경로에는 해당 비율을 정의하지 않는다. M=1이면 D=1이다. M≥2에서 임의 c∈[−1,1], d∈(0,1]을 택하고 u=(c,√(1−c²)), 수직 단위벡터 v를 잡는다. 두 단위 걸음 du±√(1−d²)v의 합은 2du이므로 C=c, D=d이다. 더 많은 걸음은 한 걸음을 같은 방향으로 분할한다. 길이를 함께 늘리면 정확도와 지속성은 그대로이며 평균 속도만 늘어난다. 그러므로 정의 자체는 좌표별 범위 외에 보편적인 상충 관계를 강제하지 않는다.

이제 b,p≥0인 원고의 편향 지속 무작위 보행(BPRW)을 보자. m=exp(−p)/(2πI₀(p))라 두면 θ=π, θ₀=0에서 두 항이 동시에 최소다. 따라서 정확한 허용 조건은 b≤m이다. 등호를 허용한다. 편향항 적분은 0이다. ψ는 편향을 뺀 원형 밀도 K₀에서 cos의 평균이다. 반대 각을 짝지으면 ψ≥0이고 연속 밀도이므로 ψ<1이다. 1−ψ=∫(1−cos θ)K₀(θ)dθ≥2πm≥2πb. 조건부 기대를 취한 각 걸음의 방향 평균 rⱼ=E cos θⱼ는 rⱼ=πb+ψrⱼ₋₁ 이다. 따라서 |r₀|≤1/2이면 모든 j에서 |rⱼ|≤1/2이다. 무편향 초기화와 정상 초기화가 모두 포함된다. 임의의 초기화에서도 rⱼ=z+(r₀−z)ψʲ, z=πb/(1−ψ)이다.

원고의 독립 동일 지수분포 걸음 길이는 방향과 독립이다. 각 길이를 총길이로 나눈 값의 평균은 교환대칭에 따라 1/M이다. 따라서 E[DC]=M⁻¹Σrⱼ=:A이다. 첫 방향을 외부에서 지정했다면 그 값을 첫 항으로 포함한다. (1−D)(1±C)≥0이므로 |CI−A|≤1−DP이고 특히 위 초기화에서 |CI|+DP≤3/2이다. 유한 p와 M≥2에서 직선 경로·정확히 축 위인 경로·순변위 0은 확률 0이므로 첫 부등식도 엄격하다. 이 관계는 실제로 가능한 개별 지표의 곱집합을 줄인다. b=0, p→∞일 때 고정 M에서 각 증분이 0에 확률 수렴해 DP→1이다. 반면 p=0, 0<b≤1/(2π)에서 독립 걸음의 평균 벡터는 양의 기울기 방향이므로 대수의 법칙에 따라 M→∞에서 CI→1이다. 두 극한을 동시에 이룰 수 없다. M이 고정돼 있어도 b=0의 큰 p에서 DP가 1에 접근하는 동안 CI가 0으로 가는 사실은 균일 초기화에서 A≤πbM 및 b≤m→0으로 따른다. 유계 p에서는 연속성과 콤팩트성에 의해 M≥2일 때 DP가 1에서 떨어져 있다. 같은 모형에 임의의 양의 길이 척도를 곱할 수 있으므로 평균 속도에 대한 추가 제약은 없다. 이 논증은 평균의 비나 제곱평균 근사 없이 성립한다. 관찰 세포 전체가 이 전이법칙을 따른다고 단정하지 않는다.

**오식 감사**  Methods의 등식은 허용 영역의 오른쪽 경계식이다. 내부는 부등식이다. 논문의 근사 곡선을 정확한 경계로 쓰지 않았다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `0871d6138232dca39a0517818734868e4f04065569a06f3cbd513ce34b0318e5`

## 흑색종 암 줄기세포가 자손 수와 산소 소비에 미치는 영향 · [interplay-internal-external-conditions-180606644](https://bioproblems.org/api/problems/interplay-internal-external-conditions-180606644)

**부분 해결** · [원문](https://arxiv.org/abs/1806.06644) · arXiv:1806.06644, The model, Eq2–Eq6 and Fig 4 · 인용 Crossref 9 (10.1038/s41598-018-24418-8)

**등록 수리 명제**  In this paper, we propose a novel model beyond the standard stochastic models of tumor development, in order to explore the effect of the density of the CSCs and oxygen on the tumor's invasive behavior.

**등록 질문**  The question of abundance of the cancer stem cells (CSCs) and its relation to tumor malignancy has, however, remained an unsolved problem and has been a subject of recent debates.

**고정한 식**  z=Rₘ(1−Cₜ) | S′=zpS | B₁′=z(1−p)S−zB₁ | Bⱼ′=2zBⱼ₋₁−lossⱼ

공개 수식에서는 모세포가 없는 빈 영역에서도 암세포가 생긴다. 그림 4에 맞춰 세포 수를 보정하고 암 줄기세포 비율의 증가 조건을 구했다.

**형식증명 (Lean 4)**  빈 상태의 반례와 보정, 다섯 세대의 총 생세포 수지 및 줄기세포 비율 증가의 필요충분조건을 증명했다. [명제](../lean/BioProblems/Statements/MelanomaLineageBudget.lean) · [증명](../lean/BioProblems/Proofs/MelanomaLineageBudget.lean)

**수치·기호 검증 (SymPy)**  세대별 출생·소실 항과 반례를 독립 전개했다. 산소 식이 포함하는 살아 있는 세포 항을 확인했다. [검증 코드](../certificates/interplay-internal-external-conditions-180606644/verify.py) · [인증서](../certificates/interplay-internal-external-conditions-180606644/certificate.json)

**별도 수학 논증**

공간적으로 일정한 순간의 반응항을 본다. S는 암 줄기세포, Bⱼ는 일반 암세포, L=S+ΣBⱼ이고 접촉 억제에는 죽은 세포도 포함된다. 원고 Eq5의 첫 유입은 z(1−p)라서 S=0, 전체 세포 0, p<1에서도 양수다. 그림 4와 같이 분열 사건당 일반 세포 두 개가 태어나면 다음 세대 유입은 2zBⱼ₋₁이다. 1–4세대 소실 zBⱼ와 5세대 사멸 uB₅를 적용하면 L′=z(L−B₅)−uB₅이다. S>0에서 (S/L)′의 부호는 uB₅+zB₅−z(1−p)L의 부호와 같다. S=0이면 보정 반응은 S를 만들지 않고 L=0이면 비율은 정의되지 않는다. p=0,1 및 z=0도 같은 항등식으로 판정한다. 공간 변화가 있으면 분자에 D(LΔS−SΔL)이 추가된다. 산소 소비항은 −αL이므로 같은 S 비율이라도 L이 달라지면 소비가 달라진다.

**오식 감사**  공개 원고 Eq5 첫 유입의 S 인자와 다음 세대의 두 딸세포 계수를 그림 4의 사건 확률에 맞게 보정했다. 구현에서 같은 누락이 있었다고 추정하지 않는다.

**문제 분해 (로드맵)**  산소 경계와 에너지 문턱, 이동 및 죽은 세포의 공간 분포까지 결합한 침윤 형태와 악성도 판정은 남는다.

원문 파일 SHA-256  `f218c8841084cbf086f03288223f8a1e09edb73b5903a62a3f6c9fd67d7b6b4f`

## 계통 바코드로 전구세포의 운명 분기를 복원하는 한계 · [quantitative-fate-mapping-general-jcell202210028](https://bioproblems.org/api/problems/quantitative-fate-mapping-general-jcell202210028)

**부분 해결** · [원문](https://doi.org/10.1016/j.cell.2022.10.028) · PMC9708097, STAR Methods, count graph process 2, split, stochastic coal and stochastic asymm coal · 인용 38

**등록 수리 명제**  Natural and induced somatic mutations that accumulate in the genome during development record the phylogenetic relationships of cells; whether these lineage barcodes capture the complex dynamics of progenitor states remains unclear.

**등록 질문**  Natural and induced somatic mutations that accumulate in the genome during development record the phylogenetic relationships of cells; whether these lineage barcodes capture the complex dynamics of progenitor states remains unclear.

**고정한 식**  a+b+c=N | J=2a+c, K=2b+c | max(0,k−N)≤z≤⌊k/2⌋

분화한 두 계통의 세포 수를 알아도 대칭·비대칭 분열의 횟수는 하나로 정해지지 않는다. 양립하는 모든 정수 조합과 자매세포 쌍의 범위를 구했다.

**형식증명 (Lean 4)**  분화 비율 정규화, 분열 횟수 해집합과 짝홀 조건, 최소수 보정, 표본 내 자매쌍 범위를 증명했다. [명제](../lean/BioProblems/Statements/FateBarcodeBias.lean) · [증명](../lean/BioProblems/Proofs/FateBarcodeBias.lean)

**수치·기호 검증 (SymPy)**  생성함수의 계수 합과 세 분열 방식의 동일 관측값을 검사하고 두 종류의 역방향 표집에 필요한 다항식 항등식을 확인했다. [검증 코드](../certificates/quantitative-fate-mapping-general-jcell202210028/verify.py) · [인증서](../certificates/quantitative-fate-mapping-general-jcell202210028/certificate.json)

**별도 수학 논증**

두 자손이 모두 첫 유형인 부모 a, 모두 둘째인 부모 b, 하나씩인 부모 c를 둔다. 최소 a,b≥4이면 c≥0, c≤min(J−8,2N−J−8), c≡J (mod 2)가 정확한 조건이고 a=(J−c)/2, b=N−a−c이다. N=12, J=12일 때 (4,4,4), (5,5,2), (6,6,0)이 모두 된다. 비대칭 분열을 금한 주 분석은 c=0인 해만 남는다.

한 번의 배가 뒤 2N개 중 k개를 고르게 표집하자. 자매쌍 z개의 부모를 고르고 나머지 중 k−2z명의 부모와 각 한 자녀를 고르는 방법은 C(N,z)C(N−z,k−2z)2^(k−2z)이다. 전체 합은 (1+2x+x²)^N의 k차 계수 C(2N,k)다. N=0에서는 k=0인 퇴화분포다. 비대칭 분열에서 양쪽 표본 k₁,k₂의 공통 부모 수는 첫 표본을 고정한 뒤 C(k₁,z)C(N−k₁,k₂−z)/C(N,k₂)를 따른다. 두 법칙은 서로 다른 분열 방식에 관한 정보를 담으므로 주변합의 비유일성을 바코드 전체의 비식별성으로 확대하지 않았다.

**오식 감사**  두 분화 확률에 제시된 2a+c, 2b+c는 합이 2이므로 각각 2로 나눈다. split의 잔여 배정도 N=12, 확률 (1/2,0,1/2), 최소 (4,4,0)에서 첫 그룹이 2로 줄어든다. 최소량을 먼저 확보하고 남은 정수를 배분하면 이 제약을 만족한다.

**문제 분해 (로드맵)**  시점·계통수·사멸과 바코드 유실을 포함한 전체 자료에서 전구세포 수와 분기 시점이 얼마나 구별되는지는 남는다.

원문 파일 SHA-256  `0206c42278fdcc6adbefaee379bcd1b4e83dad227781eeb05d8919fd479746a8`

## 암세포에서 p53과 산화적 인산화의 에너지 수지 · [p53-orchestrates-cancer-metabolism-240418613](https://bioproblems.org/api/problems/p53-orchestrates-cancer-metabolism-240418613)

**부분 해결** · [원문](https://arxiv.org/abs/2404.18613) · arXiv:2404.18613, Mathematical framework labels 20–33 and Fig 7 · 인용 Crossref 20 (10.1007/s11538-024-01346-5)

**등록 수리 명제**  This study introduces a comprehensive mathematical model, integrating essential p53 targets, offering insights into how p53 orchestrates its targets to redirect cancer metabolism towards an OXPHOS-dominant state.

**등록 질문**  Yet, the molecular mechanisms remain elusive.

**고정한 식**  2g=l+i, i=b=t, n=2g−l | z=b+3t+n, v=t | 2w=z+v | u=−h+3g+t+2.5z+1.5v

정상상태에서 산소 소비 속도와 젖산 생성, ATP 사용량을 연결했다. 산화적 인산화가 지정한 해당과정 기준을 넘는 조건도 구했다.

**형식증명 (Lean 4)**  논문 식 23–33의 정상 수지에서 산소·젖산·에너지 항을 제거 계산하고 두 형태의 피루브산탈수소효소 총량을 증명했다. [명제](../lean/BioProblems/Statements/WarburgFluxAccounting.lean) · [증명](../lean/BioProblems/Proofs/WarburgFluxAccounting.lean)

**수치·기호 검증 (SymPy)**  아홉 개의 독립 수지식을 동시에 풀어 산소 소비와 ATP 관계를 확인했다. [검증 코드](../certificates/p53-orchestrates-cancer-metabolism-240418613/verify.py) · [인증서](../certificates/p53-orchestrates-cancer-metabolism-240418613/certificate.json)

**별도 수학 논증**

식에 나온 속도를 순서대로 h(포도당 인산화), g(해당), e(다른 경로로 유출), l(젖산 생성), i(피루브산 이동), b(활성 효소 반응), t(시트르산 회로), n(환원력 이동), z와 v(두 전자 운반체 산화), w(산소 소비), u(ATP 사용)로 둔다. h=g+e이고 대사물 농도가 일정하면 i=b=t=n, z=5t, v=t, w=3t, l=2g−t가 된다. 따라서 u=2g+5w−e이다. 호흡 사슬 ATP 기여 2.5z+1.5v=14t가 기준 2g보다 큰 조건은 7t>g이고, 실제 유출을 차감한 3g−h와 비교하면 14t>2g−e이다. 시트르산 회로의 기질수준 인산화 t는 호흡 사슬 기여에서 뺐다. 비음수 흐름에서는 0≤t≤2g이다. 식 20과 21의 합에서는 두 상태 전환 항이 소거돼 총량이 k₅₁/k₅₄가 된다.

**오식 감사**  식 33의 산소 변수는 누적량이다. 산소 소비가 양수일 때 속도가 일정해도 누적량의 도함수는 0이 아니다. 기호의 의미를 구별했다.

**문제 분해 (로드맵)**  p53 변화가 이 흐름으로 이어지는 전체 비선형계의 평형 존재, 분기와 안정성 및 측정치 연결은 남는다.

원문 파일 SHA-256  `283414bfc70d9a55317e9cdf9485b902eef7a0250869c3fea5a2842dc040ae1a`

## 혈중 종양 표지 단백질로 산 세포와 죽은 세포의 기여를 구별하는 한계 · [multicompartment-modeling-protein-shed-41598020738668](https://bioproblems.org/api/problems/multicompartment-modeling-protein-shed-41598020738668)

**부분 해결** · [원문](https://doi.org/10.1038/s41598-020-73866-8) · PMC7542472, Methods Eqs 4, 8–15, Table 2 and shell recursion before Eq 9 · 인용 5

**등록 수리 명제**  Complementary to experimental efforts, mathematical approaches have been employed to effectively simulate the kinetics of detectable surface proteins (e.g., CA-125) shed into the bloodstream.

**등록 질문**  A major reason is that the dynamic relationship between proliferating and necrotic cell populations during vascularized tumor growth, and the associated extra- and intra-cellular protein outflux from these populations into blood circulation remains poorly understood.

**고정한 식**  vᵢ/(πh)=(2i−1)σ²+2σδ | qₜ₊₁=(1−kΔ)qₜ+Δ(Σuᵢ+uH)

혈중 단백질 시계열로 복원되는 총 유입량과 층별 기여를 나눴다. 중심 혈관 부피를 중복해서 세는 경우를 보정했다.

**형식증명 (Lean 4)**  중심부 반례, 각 고리 부피의 차분·점화식, 혈중 총 유입량 역산 및 두 관측 방정식의 유일성 조건을 증명했다. [명제](../lean/BioProblems/Statements/PlasmaShellBalance.lean) · [증명](../lean/BioProblems/Proofs/PlasmaShellBalance.lean)

**수치·기호 검증 (SymPy)**  첫 층의 부피 오차와 점화식, 총 유입량 및 관측 행렬의 계수를 확인했다. [검증 코드](../certificates/multicompartment-modeling-protein-shed-41598020738668/verify.py) · [인증서](../certificates/multicompartment-modeling-protein-shed-41598020738668/certificate.json)

**별도 수학 논증**

식 12는 표지 종류에 따라 살아 있는 세포의 가중합이나 사멸 유량의 가중합을 택한다. 서로 다른 표지의 신호를 임의로 합치지 않는다. 시간 간격 Δ>0과 소실률 k, 배경 uH가 알려져 있으면 총 유입은 (qₜ₊₁−qₜ)/Δ+kqₜ−uH이다. 시간에 따른 해는 r=1−kΔ, Uⱼ=Σuᵢⱼ+uH에 대해 qₜ=rᵗq₀+ΔΣⱼ₌₀ᵗ⁻¹ r^(t−1−j)Uⱼ로 귀납한다. 연속 모형은 rᵗ 대신 exp(−kt)와 대응 적분을 쓴다. 소실을 포함해 모든 비음수 입력에서 오일러 단계가 비음수일 조건은 kΔ≤1이다.

양의 가중치 a,b인 두 층에서 (x,y)에 ε(b,−a)를 더하면 총량이 같다. 비음수성 허용 구간은 [−x/b,y/a]다. 관측이 0이고 다른 기여가 없으면 두 층이 모두 0이다. 같은 두 미지량에 독립인 관측 (c,d)를 추가하면 ad−bc≠0에서 유일하다. 여러 시간의 관측에서 이 모호성이 남는지는 성장 동역학에 달려 있다.

**오식 감사**  명제 1의 첫 층을 원판으로 두면 일반항과 πhδ²만큼 차이 난다. 중심 혈관을 제외한 고리라면 첫 항을 πh(σ²+2σδ)로 바꿔야 한다. 원판을 유지하면 2층은 직접 계산하고 3층부터 점화식을 쓴다.

**문제 분해 (로드맵)**  층별 증식·사멸과 유출을 모두 결합한 모형에서 단일 시계열로 구별되는 매개변수의 전체 범위는 남는다.

원문 파일 SHA-256  `6b46df5860f34db5291a212e28679f6084eacaf6e1a8370ac18eefefd36338ae`

