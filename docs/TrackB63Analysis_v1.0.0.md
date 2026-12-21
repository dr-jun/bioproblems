# BioProblems Track B 63 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 침윤 가지의 길이 차이로 암세포 사슬과 종양의 결합을 알 수 있는가 · [emergent-behaviors-cellular-automaton-nalpcbi1002314](https://bioproblems.org/api/problems/emergent-behaviors-cellular-automaton-nalpcbi1002314)

**부분 해결** · [원문](https://doi.org/10.1371/journal.pcbi.1002314) · PMC3245298, Eqs. 1–2, Fig. 4c, Fig. 5c and Table 2 · 인용 53 · RCR 1.15

**등록 수리 명제**  The formation of the invasive cell chains and their interactions with the primary tumor mass and host microenvironment are not well understood.

**등록 질문**  The formation of the invasive cell chains and their interactions with the primary tumor mass and host microenvironment are not well understood.

**고정한 식**  ψ=Σᵢ|ℓᵢ−ℓ̄|/(nℓ̄), ℓ̄=Σᵢℓᵢ/n | Aᵢₙᵥ/Aₜᵤₘ=(Rₑ/R)²−1

침윤 가지가 뻗는 방향의 불균등도에 정확한 상한을 주고, 면적비의 비선형성만으로 원발 종양과 침윤 가지의 동적 결합을 판정할 수 없음을 보였다.

**형식증명 (Lean 4)**  정규화 길이의 평균 절대편차 상한, 비음수 반지름비의 유일성과 독립적인 두 일정 속도 반지름에서 면적비가 직선이 아닌 반례를 증명했다. [명제](../lean/BioProblems/Statements/InvasionSectorGeometry.lean) · [증명](../lean/BioProblems/Proofs/InvasionSectorGeometry.lean)

**수치·기호 검증 (SymPy)**  한 구역 집중 시 상한, 면적비 곡률과 표 2의 0.17·0.19를 각각 만드는 서로 다른 구역 배열을 확인했다. [검증 코드](../certificates/emergent-behaviors-cellular-automaton-nalpcbi1002314/verify.py) · [인증서](../certificates/emergent-behaviors-cellular-automaton-nalpcbi1002314/certificate.json)

**별도 수학 논증**

구역별 평균이 정의되고 합이 양수일 때 xᵢ=ℓᵢ/Σℓⱼ로 놓으면 ψ=Σ|xᵢ−1/n|이다. min(xᵢ,1/n)≥xᵢ/n을 합하면 0≤ψ≤2(1−1/n)이 된다. 모두 같을 때 최소, 한 구역에만 길이가 있을 때 최대다. 모든 길이에 양수를 요구하면 n>1에서 최대 대신 상한이다. 길이 총합이 0이거나 빈 구역의 평균을 정하지 않았으면 원식으로는 계산할 수 없다. 구역 순서를 바꾸어도 ψ가 같고 각 평균을 보존하면서 가지 수나 개별 길이를 바꿀 수 있으므로 사슬의 연결 방식은 복원되지 않는다.

그림 4a의 유효 바깥 반경 Rₑ는 가지 끝까지 거리의 평균이다. 면적비 ρ가 주는 것은 Rₑ/R=√(1+ρ)뿐이다. 두 독립 운동 R′=1, Rₑ′=3, 초기 반경 1과 2는 항상 순서를 유지하는데도 비율은 비선형이다. 반대로 R′=1, Rₑ′=Rₑ/R이면 두 번째 속도가 첫 번째 상태에 의존하는데도 비율은 일정하다. 더 일반적으로 Rₑ′=Rₑ/R+R²/(2Rₑ)로 두면 비율 기울기가 정확히 1이다. 따라서 이 지표만으로는 동적 상호작용을 판정할 수 없다.

**오식 감사**  그림 4a 전후의 직선성에 의한 결합 판정은 일반적으로 양방향 모두 성립하지 않는다. 식 2는 구역별 평균의 단순평균이라 가지 수 가중평균과 구분했다.

**문제 분해 (로드맵)**  실제 세포자동자에서 국소 기질 변화와 세포 이동이 사슬의 생성·분기에 미치는 결합 효과는 남는다.

원문 파일 SHA-256  `8f6f14bda207ed588e0ec9c582bb2d7e16f80ab62ad53014cd5660777be1a7e8`

## 암세포 주기별 약물 효과가 전체 증식과 사멸을 가르는 기준 · [modeling-cancer-drug-responses-4146702339122z](https://bioproblems.org/api/problems/modeling-cancer-drug-responses-4146702339122z)

**부분 해결** · [원문](https://doi.org/10.1038/s41467-023-39122-z) · PMC10257663, Fig. 1 and Methods Eqs. 1–12, 28-step chain · 인용 43 · RCR 3.98

**등록 수리 명제**  Identifying effective therapeutic treatment strategies is a major challenge to improving outcomes for patients with breast cancer.

**등록 질문**  Identifying effective therapeutic treatment strategies is a major challenge to improving outcomes for patients with breast cancer.

**고정한 식**  xᵢ′=rᵢ₋₁xᵢ₋₁−(rᵢ+dᵢ)xᵢ, x₁′=2r₂₈x₂₈−(r₁+d₁)x₁ | K=2∏ᵢrᵢ/(rᵢ+dᵢ)

28단계 세포주기 전체에서 개체수가 장기적으로 증가하는지 가르는 정확한 기준을 구했다. 진행과 사멸을 같은 상수로 합치면 그 판정이 바뀔 수 있다.

**형식증명 (Lean 4)**  유한 단계의 총수 변화식, 두 단계 순환 이득 조건, 사멸률 첨자가 바뀌어 성장 부호가 뒤집히는 반례와 보정 수지를 증명했다. [명제](../lean/BioProblems/Statements/PhaseChainGrowth.lean) · [증명](../lean/BioProblems/Proofs/PhaseChainGrowth.lean)

**수치·기호 검증 (SymPy)**  두 단계 특성식과 28단계 시험행렬의 특성다항식, 누락된 세 연결을 채운 모든 열의 합과 사멸률 반례를 확인했다. [검증 코드](../certificates/modeling-cancer-drug-responses-4146702339122z/verify.py) · [인증서](../certificates/modeling-cancer-drug-responses-4146702339122z/certificate.json)

**별도 수학 논증**

식 1–5와 세포주기 그림의 4×2개 G1 단계, 4×5개 S-G2 단계를 순서대로 나열한다. 농도를 고정하고 rᵢ>0, dᵢ≥0이라 하자. 각 단계 사멸 전 진행 확률이 rᵢ/(rᵢ+dᵢ)이고 마지막 단계에서 두 딸세포가 나온다. 합산하면 내부 이동은 모두 소거되어 총 변화량은 r₂₈x₂₈−Σdᵢxᵢ다. 행렬식의 순열 전개에서 대각선과 전체 순환만 남아 특성식은 ∏(λ+rᵢ+dᵢ)−2∏rᵢ다. −min(rᵢ+dᵢ) 오른쪽의 유일한 실근은 K−1과 같은 부호다. 복소근은 각 인수의 절댓값을 비교하면 이 실근 이상인 실수부를 가질 수 없다. 양의 진행률로 기약인 행렬의 좌우 지배 고유벡터는 양수라서 임의의 비음수 비영 초기량에 대해 K>1이면 지수 증가, K<1이면 소멸, K=1이면 유한 양의 평형으로 수렴한다. 진행률이 0인 단계가 있으면 순환이 끊기고 특성근은 −(rᵢ+dᵢ)뿐이다. 사멸률도 0인 정지 단계는 잔류량을 보유한다.

약물에 따른 임의 두 정적 조건의 지배근도 같은 방법으로 비교할 수 있다. 비교 기준 λ에서 모든 분모가 양수이면 2∏rᵢ/(λ+rᵢ+dᵢ)와 1의 비교로 충분하다. 시간변동 농도는 이 정적 기준으로 판정하지 않는다.

**오식 감사**  식 5에서 i=2,3,4의 첫 단계 연결식이 빠져 직전 군 마지막 단계에서 βᵢ₋₁로 들어오게 보완했다. 식 8의 γ₁은 단계별 정의라면 γ₂다. α=β=1, γ₁=0, γ₂=2에서 인쇄식과 보정식의 성장 부호가 반대다.

**문제 분해 (로드맵)**  시간에 따라 달라지는 약물 조합과 반응 이질성을 포함한 유방암 치료 전략의 비교는 남는다.

원문 파일 SHA-256  `15aff329cd3dacc29c3530ecf1d99db653a7b9dd2a283859def72f0c0d0b4edc`

## 종양 부피에 따라 비장의 추적자 섭취가 달라지는 범위 · [physiologically-based-pharmacokinetic-13550023009587](https://bioproblems.org/api/problems/physiologically-based-pharmacokinetic-13550023009587)

**부분 해결** · [원문](https://doi.org/10.1186/s13550-023-00958-7) · PMC9898489, sensitivity Eq. 1 and tumor sink Fig. 5, 0–1500 mL · 인용 6 · RCR 0.73

**등록 수리 명제**  Additionally, the effect of tumor burden on organ uptake remains unclear.

**등록 질문**  Additionally, the effect of tumor burden on organ uptake remains unclear.

**고정한 식**  Sᵢⱼ=(ΔPKⱼ/Δpᵢ)(pᵢ/PKⱼ) | L(V)=1−Cmax(V)/Cmax(0)

비장 섭취량이 20% 넘게 줄어드는 기준과 모의실험이 보고한 약 550 mL의 의미를 분리했다. 양 끝점과 낮은 부피의 값만으로 전환점이 정해지지 않는다.

**형식증명 (Lean 4)**  상대 변화량의 비, 입력·출력 단위 불변성과 첨자 반례, 20% 초과의 엄격한 경계를 증명했다. [명제](../lean/BioProblems/Statements/TumourSinkElasticity.lean) · [증명](../lean/BioProblems/Proofs/TumourSinkElasticity.lean)

**수치·기호 검증 (SymPy)**  민감도 단위 환산과 첨자 반례, 최대치의 할선 기울기, 같은 끝값을 갖는 세 가지 선형 보간을 검사했다. [검증 코드](../certificates/physiologically-based-pharmacokinetic-13550023009587/verify.py) · [인증서](../certificates/physiologically-based-pharmacokinetic-13550023009587/certificate.json)

**별도 수학 논증**

식 1의 설명대로 비영 기준값에서 같은 입력을 교란하고 그 상대 변화로 나누어야 단위가 소거된다. pᵢ=5, pⱼ=10, PKⱼ=10, Δpᵢ=1, ΔPKⱼ=2인 예에서 올바른 값은 1이고 표기의 값은 2다. 0 mL에서는 상대적 입력변화를 정의할 수 없으므로 양의 기준 농도로 나눈 절대 부피당 변화를 쓴다.

그림 5의 비장 최대농도 C가 양의 C(0)에 대해 감소한다면 20% 초과 집합은 C(V)<0.8C(0)인 상부 구간이다. 연속이고 엄격 감소하면 경계가 유일하고 경계 자체는 초과하지 않는다. 평탄부가 있으면 20% 등위구간의 오른쪽 끝이 기준이다. 예시로 200 mL 이하 구간의 대표 손실 8.5%를 200 mL에 고정하는 추가 제약을 주어도, (0,0),(200,0.085),(v,0.2),(1500,0.41)을 잇는 선형 보간은 모든 200<v<1500에서 엄격 증가한다. 이는 점별 모의자료를 복구한 것이 아니며 8.5%를 실제 200 mL 관측치라고 전제하지 않는다. 550 mL는 논문 모의조건에서의 근사 결과다. 3.7–12.7%로 보고된 낮은 부피의 범위는 20% 미만이다.

**오식 감사**  식 1의 입력 교란은 Δpᵢ인데 분자 척도는 pⱼ로 인쇄됐다. 같은 입력의 상대 변화라는 정의에서는 pᵢ가 맞다. 실제 계산 프로그램의 첨자까지 잘못됐다고 추정하지 않았다.

**문제 분해 (로드맵)**  장기별 동역학과 혈류 변이의 결합을 포함한 원 PBPK 모형에서 전체 부피 범위의 인과 반응은 남는다.

원문 파일 SHA-256  `cffc2b37951b52b6e6d3d30be451947d44d0a1b32277ff3e4c3876015f76e864`

## 분화할 수 있는 최종 세포 종류가 많아지면 되돌아갈 길이 사라지는가 · [evolution-hierarchy-irreversibility-theoreti-asnexuspgad454](https://bioproblems.org/api/problems/evolution-hierarchy-irreversibility-theoreti-asnexuspgad454)

**부분 해결** · [원문](https://doi.org/10.1093/pnasnexus/pgad454) · PMC10776358, Eqs. 1–6, Figs. 2–6, perturbation radius 0.4 and feedback arc sets · 인용 2 · RCR 0.15

**등록 수리 명제**  By using a mathematical model, here we show that the network of differentiation potency (differentiation diagram) becomes necessarily hierarchical and irreversible by increasing the number of terminally differentiated states under certain conditions. The study also provides a new perspective on the structure of gene regulatory networks that produce hierarchical and irreversible differentiation diagrams.

**등록 질문**  However, the conditions and selection pressures that give rise to these characteristics remain poorly understood.

**고정한 식**  xᵢ′=H(Jᵢx−θᵢ)−xᵢ, H(0)=1 | δ=2/5 | H(x−y/4−8/25)

최종 세포 유형이 지수적으로 늘어도 전구세포 사이의 양방향 전이가 남는 망을 만들었다. 분화의 비가역성은 최종 유형 수 하나로 강제되지 않는다.

**형식증명 (Lean 4)**  같은 유전자 쌍이 한 번에 모두 켜질 수 없는 부등식, 이미 정해진 쌍의 유지와 전구세포 간 양방향 전이에 필요한 거리 부등식을 증명했다. [명제](../lean/BioProblems/Statements/DifferentiationGateCycles.lean) · [증명](../lean/BioProblems/Proofs/DifferentiationGateCycles.lean)

**수치·기호 검증 (SymPy)**  두 경계의 여유, 전환 반지름과 k=1부터 6까지 독립 쌍의 종착점 개수를 검증했다. [검증 코드](../certificates/evolution-hierarchy-irreversibility-theoreti-asnexuspgad454/verify.py) · [인증서](../certificates/evolution-hierarchy-irreversibility-theoreti-asnexuspgad454/certificate.json)

**별도 수학 논증**

식 1–2의 연속시간 모형에 k≥1개의 독립 쌍 (xᵢ,yᵢ)을 둔다. x의 스위치는 H(x−y/4−8/25), y는 반대다. 00에서 반지름 2/5의 교란으로 두 스위치를 동시에 켜려면 (3/4)(x+y)≥16/25여야 하므로 불가능하다. 한 축으로 2/5를 움직이면 원하는 하나를 켠다. 각 구역 안에서는 대응 꼭짓점까지 직선으로 수렴한다. 10에서 두 경계까지 거리는 (1−8/25)/√(17/16)과 (1/4+8/25)/√(17/16)로 모두 2/5를 넘는다. 01도 같다. 그러므로 쌍은 00에서 10 또는 01로 전이하고 이후 바뀌지 않는다.

상시 꺼진 두 변수 q₁,q₂는 영행과 문턱 1로 두고, 추가 변수 w의 스위치는 H(s−1/2), s=w+q₁−q₂−Σ(xᵢ+yᵢ)로 둔다. 모든 계수와 문턱은 [−1,1]에 든다. 한 교란 뒤 켜진 쌍 스위치 수를 j라 하면 s′=H(s−1/2)−j−s다. j≥1이면 양의 영역에서도 s가 1/2 아래로 내려가고 w는 0으로 간다. j=0이면 s가 1/2 양쪽에서 0과 1로 갈린다. 원점에서는 w,q₁을 각각 δ/√2 올리고, w=1에서는 w를 δ/√2 내리면서 q₂를 그만큼 올리면 서로 전환한다. 양쪽 모두 엄격한 부등식이므로 열린 방향 집합이 있다. 각 쌍을 차례로 정하면 도달 가능한 종착점은 정확히 2ᵏ개이며 시작 상태의 두 방향 순환은 사라지지 않는다. 대조군으로 세 추가 변수를 모두 항상 꺼 두면 종착점 수는 같고 순환은 없다. 연속 구면에서는 위 결론이 성립하며 유한 표본에서는 각 필수 방향 집합을 한 번 이상 뽑을 양의 확률이 있다.

**오식 감사**  식 5의 근사는 일반 망에서 등식이 아니다. 이 예는 적합도만으로 내리는 필연성 해석을 제한한다. 그림 5의 표본별 경향 자체를 반증하지 않는다.

**문제 분해 (로드맵)**  원문의 고정 차원 유전 알고리즘과 유한 교란 표본에서 조건부 빈도 및 비가역성 경향이 생기는 선택압 정량화는 남는다.

원문 파일 SHA-256  `8227f5d1e35e8a7b8157c2457edb261f3b2810eee828e14d03b4647c19110261`

## 세 가지 줄기세포 분화 상태를 유지하는 유전자 연결망의 필요충분조건 · [structural-requirements-discrimination-cell-di-11070900](https://bioproblems.org/api/problems/structural-requirements-discrimination-cell-di-11070900)

**완전 증명** · [원문](https://arxiv.org/abs/1107.0900) · arXiv:1107.0900, Modeling framework, S1/S2, General observations, Structural properties, Observations 1–2 and building blocks figure · 인용 0 · Crossref 10.3182/20110828-6-it-1002.00296

**등록 수리 명제**  Mathematical models of stem cell differentiation are commonly based upon the concept of subsequent cell fate decisions, each controlled by a gene regulatory network. These networks exhibit a multistable behavior and cause the system to switch between qualitatively distinct stable steady states.

**등록 질문**  We reveal structural network properties which are necessary and sufficient to realize distinct steady state patterns required for cell differentiation.

**고정한 식**  ẋᵢ=−kᵢxᵢ+∏φᵢⱼ(xⱼ) | S1={100,010,001}, S2={000,110,101}

세 발현 구간을 각각 유지하는 데 필요한 연결과 충분한 연결을 양방향으로 분류했다. 약연결망 19,008개 중 첫 유형 206개, 둘째 유형 242개를 재현했다.

**형식증명 (Lean 4)**  경계면의 부등식 충돌, 각 입력의 논리 조건 변환, 둘째 도식이 첫 유형을 보장하지 않는 반례와 계수 산술을 증명했다. [명제](../lean/BioProblems/Statements/StemBoxNetworks.lean) · [증명](../lean/BioProblems/Proofs/StemBoxNetworks.lean)

**수치·기호 검증 (SymPy)**  각 행의 27가지 입력에서 경계 조건과 원문 그림의 동치를 검사하고, 19,683개 전체 연결행렬과 약연결 필터의 결과를 재현했다. [검증 코드](../certificates/structural-requirements-discrimination-cell-di-11070900/verify.py) · [인증서](../certificates/structural-requirements-discrimination-cell-di-11070900/certificate.json)

**별도 수학 논증**

논문에서 안정 상태는 직사각형의 순방향 불변성으로 정의된다. 개별 고정점의 점근안정성이나 원하지 않는 추가 상태의 배제는 요구하지 않는다. 먼저 각 좌표의 낮은 구간 [0,L]과 높은 구간 [H,U]가 0<L<H<U인 경우를 보인다. 생산량을 kᵢ로 나눈 값을 F라 쓰면 낮은 상면에서 F≤L, 높은 하면에서 F≥H, 높은 상면에서 F≤U가 필요충분하다. 나머지 하한은 자동이다. 필요성은 외향 미분의 배제, 충분성은 벡터장의 국소 Lipschitz 성질과 직사각형 사영까지의 거리 제곱에 대한 Grönwall 부등식으로 따른다. 각 면의 극값은 조절 부호로 정해지는 꼭짓점에서 얻는다.

높은 목표 상태에서 낮은 입력이 활성자이면 입력 0에서 생산량이 0이므로 불가능하다. 또 각 높은 목표와 각 낮은 목표를 비교할 때 높은 쪽의 생산량을 더 크게 만들 수 있는 입력, 즉 낮음→높음으로 바뀌는 활성자 또는 높음→낮음으로 바뀌는 억제자가 적어도 하나 필요하다. 없으면 두 면의 대표 꼭짓점에서 단조성으로 F높음≤F낮음이 되어 모순이다. S1에서는 각 행의 타 입력 두 개가 부재 또는 억제이고, 자기활성이 있거나 나머지 둘이 모두 억제해야 한다. S2의 첫 행은 자기활성 필수, 나머지는 부재 또는 억제다. S2의 둘째·셋째 행은 서로를 활성화할 수 없고 자기활성이 있거나 첫째가 활성자이며 맞은편이 억제자여야 한다.

충분성도 구체적으로 구성할 수 있다. 자기활성이 있을 때 그 입력, 없을 때 위에서 강제된 두 입력을 분리용으로 택한다. 모든 높은 목표에서 분리용 인수의 값은 1에 임의로 가깝고 각 낮은 목표에서는 적어도 한 인수가 임의로 작도록 L,H 사이에 가파른 Hill 전환을 둔다. 나머지 억제자는 [0,U]에서 1에 가깝게 만든다. S2에서 자기활성과 첫째 활성자가 공존하면 첫째 역시 높은 목표에서 높아 같은 전환을 쓸 수 있다. 모든 인수는 [0,1] 안에 있다. 최대 생산 척도와 분해율의 비를 (H,U) 안에 고르고 오차를 충분히 작게 하면 세 면 조건이 동시에 엄격하게 성립한다. 각 행은 독립적으로 선택할 수 있다.

약연결은 세 점 중 고립점이 없다는 조건이다. 전체에서 고립 경우를 빼면 3⁹−(3·3⁵−2·3³)=19008이다. S1의 행 선택은 6³이며 고립점별 4개에서 중복을 빼면 206이다. S2는 4·8²에서 고립점별 4,6,6개를 빼고 2개를 더해 242다. S2에서 자기활성 세 개에 1→2,1→3 활성만 있는 망은 S1의 010에서 첫 입력을 0으로 둘 수 있어 둘째 높은 하면 조건을 어긴다.

등호를 허용하는 원문 정의의 퇴화 구간에는 다음의 유한 필요충분 판정을 쓴다. 각 연결마다 서로 다른 끝점 0,L,H,U에서 함수값을 한 번씩만 변수화하고, 정의 1의 순서·범위·0값과 위 세 면의 극값 부등식을 모든 지정 직사각형에 대해 부과한다. 폭이 0이면 위아래 부등식을 동시에 부과한다. 해가 없으면 실현 불가능하다. 해가 있으면 인접 표본값 사이를 3s²−2s³ (0≤s≤1)로 보간하고 마지막 점 U에서의 값 v를 극한값 b에 잇는 꼬리 b+(v−b)exp(−(x−U)²)를 붙인다. 각 조각의 끝 미분이 0이라 C¹이고, 엄격 단조 해석에서는 서로 다른 끝점 간 값의 부등호도 엄격하게 준다. 허용되는 비엄격 단조에서 같은 값은 상수 보간한다. 이로써 원 정의의 경계를 포함한 판정도 양방향이다. 206·242는 분리된 구간의 실현 가능 연결망 수이며 모든 퇴화 구간에서 동일하다는 주장은 아니다.

**오식 감사**  Observation 2 첫 방향에 적힌 S1은 반례가 있어 S2로 고쳐야 한다. Observation 1은 두 문장이 같은 방향이어서 역방향을 경계면 비교로 별도 증명했다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `4ccc6283219e08fdd96f5ba965b09403d0598d731117e6152eea63d402e25ad1`

## 폐경 전후 유방암 발생률의 꺾임과 반등에 필요한 부호 조건 · [hormonal-regulation-breast-cancer-pmid41356066](https://bioproblems.org/api/problems/hormonal-regulation-breast-cancer-pmid41356066)

**부분 해결** · [원문](https://pubmed.ncbi.nlm.nih.gov/41356066/) · PMC12676425, Eqs. 1–7, Section 6, Propositions 6.1, 6.4 and 6.5 · 인용 0 · RCR 0.00

**등록 수리 명제**  It suggests a shift in the underlying carcinogenic dynamics, but the mechanistic basis remains poorly understood.

**등록 질문**  It suggests a shift in the underlying carcinogenic dynamics, but the mechanistic basis remains poorly understood.

**고정한 식**  c=α₁(2x₃−1)−β₁−μ₁(1−x₅) | w=−x₄, w′=cw+μ₁x₃(−x₆) | h′=μ₀N₀w

발생률 기울기가 완만해지려면 음의 계수가 외부 유입까지 이겨야 한다. 원문의 돌연변이율 문턱 부호와 시간에 따라 모수를 바꿀 때의 상태 보정항을 구했다.

**형식증명 (Lean 4)**  명제 6.1의 반례와 정확한 동치, 두 모수 변화의 전체 상태 차이, 기울기 감소 조건을 증명했다. [명제](../lean/BioProblems/Statements/IncidenceHookSign.lean) · [증명](../lean/BioProblems/Proofs/IncidenceHookSign.lean)

**수치·기호 검증 (SymPy)**  문턱 재배열, 상태 차 보정항과 음의 계수 아래에서도 강제항에 따라 부호가 달라지는 예를 확인했다. [검증 코드](../certificates/hormonal-regulation-breast-cancer-pmid41356066/verify.py) · [인증서](../certificates/hormonal-regulation-breast-cancer-pmid41356066/certificate.json)

**별도 수학 논증**

식 1–6을 그대로 상태방정식으로 해석한다. x₅<1일 때 c<0은 μ₁>[α₁(2x₃−1)−β₁]/(1−x₅)와 동치다. x₅=1이면 μ₁에 무관하다. α₁=0, β₁=1, μ₁=1/4에서는 모든 0≤x₅<1에서 c<0이지만 인쇄된 하한은 1 이상이다. 실제로 μ₂=α₃=1, M=2, α₂=β₂=0이면 f=e^(−t), x₅=exp(1−e^(−t)−t)∈(0,1)이고 x₃′=1−x₃−(1−x₅)x₃/4라 t>0에서 0<x₃<1이다. 따라서 미도달 상태를 쓴 반례가 아니다.

f′≤0이면 적분인자로 x₆≤0이고 F=μ₁x₃(−x₆)≥0이다. w는 적분인자로 비음수다. μ₀N₀가 양의 상수일 때 w>0에서 기울기 감소는 c<−F/w와 동치이며 반등은 반대 부등호다. w=0이면 w′=F이다. μ₀N₀가 변하면 매끄러운 각 구간에서 c에 (log(μ₀N₀))′를 더하고 도약점에서는 좌우의 곱을 비교한다. 예컨대 처음에 α₁=2, β₁=1, μ₁=1/4와 위 x₅를 쓰면 짧은 양의 시간에 c>0, w>0이고 w′>0이다. 잠시 α₁=μ₁=0으로 두면 w′=−w<0이다. 충분히 빨리 원래 값으로 되돌리면 연속인 x₃,x₅가 1 근처여서 c>0이고 w′>0이다. 식 1–6에서 원하는 세 구간의 존재를 보인다. 실제 연령 적합값을 주장하지 않는다.

x₃ 변화 e를 포함하면 α₁을 d만큼 낮춘 때의 c 변화는 −d(2x₃−1)+2(α₁−d)e이고, β₁을 d 낮춘 때는 d+2α₁e다. x₅가 같다는 조건이다. 따라서 두 번째 경우 전환 직후 양수가 되려면 연속 상태에서 기존 c+d>0이어야 한다. c+d=0이면 우측 미분 등 추가 검토가 필요하다. 또 x₄=x₃′와 x₆=x₅′는 상수 모수에서는 초기값과 미분식이 일치할 때 성립하나, 모수가 바뀌면 계수 미분과 점프가 빠져 일반 항등식으로 쓸 수 없다.

**오식 감사**  식 23의 분자 부호가 반대다. 명제 6.5는 동일 상태 비교로 한정하고 6.7은 감소 크기의 여유 조건을 붙여야 한다. c의 부호만으로 실제 기울기 반등을 판단할 수 없다.

**문제 분해 (로드맵)**  시간가변 모형에서 생성함수와 상태 미분의 일치 및 실제 발생률 자료가 호르몬 기전을 유일하게 지지하는지는 남는다.

원문 파일 SHA-256  `8213cc26fd0d3741abe781ff54c4579d9b9a636182583ce86f4aeec1d462026b`

