# Track B 수리 검증 기록

판정은 등록된 질문의 범위에 따른다. 표본에서 얻은 모수 추정치와 모형의 수학적 성질을 구분한다. 인용 수는 조회 시점의 Europe PMC 또는 OpenAlex 집계다.

## 항암제 다군 시험에서 대조군을 보장하는 배정 · [multi-armed-bandit-optimal-design-150708025](https://bioproblems.org/api/problems/multi-armed-bandit-optimal-design-150708025)

[Multi-armed Bandit Models for the Optimal Design of Clinical Trials: Benefits and Challenges](https://arxiv.org/abs/1507.08025) · 1507.08025 · §§2–4, Controlled Gittins Index Approach and Tables 6–7 · [인용 557회](https://openalex.org/W1916369423)

**완전 증명** · 신규 제안인 대조군 고정 배정의 독립 분석과 기존 최적화 결과 재검증

### 등록 질문과 범위

Multi-armed bandit problems (MABPs) are a special type of optimal control problem well suited to model resource allocation under uncertainty in a wide variety of contexts.

독립 베타 사전분포와 베르누이 반응에서 유한·할인 무한 시험의 최적 보상, 고정 대조군을 둔 저자의 신규 규칙에서 성공 수와 검정력의 관계를 평가한다. 동점과 잔여 인원을 포함한다.

pᵢ=(sᵢ+sᵢ₀)/(sᵢ+sᵢ₀+fᵢ+fᵢ₀), V*=sup E Σ dᵗ p_{Aₜ}

### 결론

임상시험에서 대조군을 먼저 보장할 때 최적 배정의 재귀식과 기대 성공 수의 정확한 한계를 구했다. 저자가 제안한 배정법의 검정력 개선은 시험 규모와 검정법에 따라 달랐다.

### 별도 수학 논증과 원문 대조

논문의 기존 문헌 정리와 구분해 저자들이 제안한 Controlled Gittins 설계와 직접 비교한 두 다군 시험을 분석했다. §§2–4의 독립 베타 사전에서 성공·실패 누적 형상을 aᵢ,bᵢ>0이라 하면 우도를 곱해 성공 시 aᵢ, 실패 시 bᵢ만 1 늘어난다. 다음 성공 확률은 pᵢ=aᵢ/(aᵢ+bᵢ)이다. 이 두 후속 상태를 xᵢ⁺,xᵢ⁻라 쓰자. 앞으로 남은 배정표를 고정하고, 마지막 값 V₀=0부터 다음 재귀를 쓴다.

Vₙ(x)=maxᵢ {pᵢ+d[pᵢVₙ₋₁(xᵢ⁺)+(1−pᵢ)Vₙ₋₁(xᵢ⁻)]}.

지정된 대조 차례에는 허용 집합이 대조군 하나이며 다른 차례에는 시험군만, 제약이 없으면 전체가 허용된다. 각 집합은 유한하고 비어 있지 않다. 첫 선택의 조건부 기댓값 아래 후속 성과는 귀납적으로 Vₙ₋₁ 이하이고, 최대화하는 행동과 이후의 최대 정책으로 등호를 얻는다. 동점은 어느 최대점의 혼합도 허용된다. 실제 지수 규칙의 가치는 최대 연산을 해당 규칙의 선택으로 바꾸면 된다. 이로써 지수 규칙과 제약 최적값을 구분한다. d=1인 유한 경우도 같다. 할인 무한 시험은 0≤d<1에서 보상 꼬리가 dⁿ/(1−d) 이하다. 주기적인 대조군 위치도 상태에 넣으면 각 행동의 한 단계 오차가 d배 이하이고 최대도 이를 보존한다. 완비인 유계함수 공간에서 유일한 고정점이 존재하고 각 상태에서 최대 행동을 택해 n번 전개하면 나머지가 0으로 수렴해 최적성까지 얻는다.

고정된 실제 성공확률을 q라 할 때 조건부 기댓값을 합하면 비할인 기대 성공 수는 ΣqᵢE[Nᵢ]이다. 매 K명마다 한 명을 대조군에 배정하면 T를 K로 나눈 몫에 마지막 불완전 묶음의 대조 배정 여부를 더한 c명이 대조다. 상한은 cq₀+(T−c)max_{i≠0}qᵢ이며 알고 있는 최선의 시험군을 매번 택하면 달성된다. 표 7은 80명 중 20명 고정 시 42명, 제약 없는 상한은 48명이다. 귀무가설 q=0.3에서는 어떤 과거 의존 규칙도 기댓값이 24이다. 표 7의 WI 행 23.00은 이론 평균과 다르다. 표의 모의실험 평균만으로 오식을 단정할 수 없으므로 이론값을 따로 제시한다.

검정력은 성공 수와 별개다. 종료 상태에서 실제 기각 여부를 0 또는 1로 넣고, 배정 규칙의 행동 확률로 평균하며 다음 성공 확률로 qᵢ를 사용하고 즉시 보상은 빼고 d=1로 거꾸로 계산하면 실제 기각 확률이다. 경로에 의존하는 검정은 상태에 이력을 포함하면 된다. q가 귀무값이면 제1종 오류, 대립값이면 검정력이다. q가 귀무값에 접근하면 유한 이력 합의 연속성으로 검정력도 오류 수준에 접근한다. 따라서 균일한 80% 보장은 불가능하다. 표 6의 423명에서는 92.5%, 표 7의 별도 80명 조건에서는 34.9%로 보고됐다. 이는 원문 수치 대조이며 모의실험 난수열을 재현했다는 뜻은 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/BanditControlReserve.lean) · 베타 사후 평균의 보존, 한 단계 오차 전파, 유한 최대점 존재, 대조군 할당 비용과 귀무가설 등식

[비공허성](../lean/BioProblems/Statements/BanditControlReserve.lean) · 균일한 두 베타 사전분포와 환자 2명에서 적응 배정의 최적 기대 성공 수는 13/12다. 정해 둔 두 배정의 기댓값은 1이다.

[수치·기호 검증 (SymPy)](../certificates/multi-armed-bandit-optimal-design-150708025/verify.py) · 작은 시험의 벨먼 재귀를 모든 배정에 적용하고 표 6·7의 귀무 평균, 성공 수 상한과 검정력 범위를 확인했다.

[검증 인증서](../certificates/multi-armed-bandit-optimal-design-150708025/certificate.json) · [등록 원본과 검증 범위](../problems/multi-armed-bandit-optimal-design-150708025.json)

## 심혈관 약물의 의무 중단과 자발적 중단 후 생존 · [modeling-survival-distribution-functio-01111biom12845](https://bioproblems.org/api/problems/modeling-survival-distribution-functio-01111biom12845)

[Modeling survival distribution as a function of time to treatment discontinuation: A dynamic treatment regime approach](https://pmc.ncbi.nlm.nih.gov/articles/PMC6054909/) · PMC6054909 · §§2–3, Assumptions 1–3, Definition 1, Theorem 1 (13)–(17) · [인용 13회](https://europepmc.org/article/MED/29359317)

**완전 증명** · 출판 정리의 경계 반례와 보정 정리로 등록된 두 식별 문제 해결

### 등록 질문과 범위

There are two major challenges.

중단 시점 υ와 의무 사건 D의 전후 및 관측 사건 경계에서 모든 계획의 위험과 생존을 식별할 조건, 교란 보정식의 불편성, 중단 후 효과 구간과 기저위험을 평가한다.

λυ(t)=λ₀(t)exp(βᵀzυ(t)), K(t)=exp(−∫₀ᵗμ), f(t)=μ(t)K(t)

### 결론

자발적 중단과 강제 중단을 구별해 생존분포를 복원했다. 정리 1의 인쇄식은 임상 사건을 두 번 셀 수 있다. 위험집합 경계와 중단 후 구간을 고쳐 불편성을 증명했다.

### 별도 수학 논증과 원문 대조

§2에서 선택적 중단이 없다면 처음 발생할 의무 중단이나 임상 사건을 D라 하고 행정 검열 C와의 최솟값을 L로 둔다. 계획 υ가 L보다 앞서면 그때 선택적으로 중단한다. 의무 중단이 먼저면 그 결과를 모든 이후 계획에서 공유한다. 관측은 V와 선택 여부 Γ로 표시한다. 가정 1–3과 원문의 연속 시간 위험률 표현 아래, 잠재자료 전체에 조건화했을 때 u<L인 자발적 중단의 밀도는 f(u)=μ(u)K(u), 선택 없이 L에 이르는 확률은 K(L)이다. K′=−μK, K(0)=1이므로 적분한 질량은 정확히 1이다. 원문의 μ 하한·상한에서 유한 추적 τ라면 K≥exp(−δ₂τ), f≥δ₁exp(−δ₂τ)이다. 끝이 없는 시간축에서 이를 균일 양의 상수로 연장할 수는 없다. μ=1이 반례다.

정리 1 식 (13)의 두 번째 지시자가 V≥t이면 세 번째 집단 V≤t,Γ=0과 겹친다. 임상 사건 T와 선택 시각이 독립 단위 지수분포이고 의무 중단이 없으며 C=1, 모든 계획에서 T가 같고 β=0, θ(u)=exp(−u)로 두자. T가 먼저 발생하면 V=T이고 Γ=0이다. 이때 두 번째 항과 마지막 항의 꼬리 가중치가 모두 1이다. 사건 측도에는 양쪽이 기여하지만 연속인 기저 누적위험 측도에는 한 점이 기여하지 않는다. 추가된 기댓값은 ∫₀¹exp(−2t)dt>0이다. 연속 모형이라는 사실로 이 대각선 사건을 버릴 수 없다.

교정은 두 번째 집합을 식 (15) 뒤 그룹 b 설명대로 V>t로 두는 것이다. 시점 t에서 적분 가능한 임의의 사건·위험 기여 gυ를 생각한다. 시간과 계획에 관한 적분은 비음 부분별 또는 절대적분 가능할 때 교환한다. L≤t이면 선택 사례를 θ(V)/f(V)로 가중한 조건부 기댓값이 ∫₀ᴸθ(u)gᵤdu가 된다. Γ=0 사례에서는 ∫[L,∞)θ(u)gᵤdu를 K(L)로 나누어 포함한다. 관측 확률 K(L)이 소거되어 나머지를 정확히 채운다. L>t이면 V≤t인 선택 사례가 0~t를 채우고 나머지는 확률 K(t)로 관측된다. t 이후 계획은 t까지 경로를 공유하므로 꼬리질량을 K(t)로 나누면 된다. 이는 위험 지시자에도, 사건 시간에 평가하는 측도에도 적용된다. 경계는 L≤t 경로에 귀속한다. 선택 중단과 무관하게 관측이 끝난 경우도 이 분할에 포함된다.

식 (13)과 (14)에는 각각 gᵤ=dNᵘ−Yᵘ exp(βᵀzᵤ)dΛ₀와 zᵤgᵤ를 대입한다. 두 식의 모집단 평균은 정의 1과 독립 검열로 0이다. 그룹 c의 j번째 구간 길이는 d=t−V≥0에서 min(d,lⱼ)−min(d,lⱼ₋₁)이다. d>lⱼ이면 비었다는 §3.1 문장은 d=3, [0,1)에서 길이 1이므로 틀린다. 비는 경우는 d≤lⱼ₋₁이며 마지막 끝점이 무한이면 min(d,∞)=d다. θ가 일정하지 않으면 각 구간에 길이 대신 해당 θ 적분을 쓴다.

따라서 각 계획의 사건 측도와 위험 확률은 위 식별식으로 복원된다. 연속 계획에서는 모든 가중함수에 대한 적분값이 각 밀도를 거의 모든 곳에서 정한다. 위험 확률이 양이면 그 비가 누적위험 증분이다. 모형에서 중단 전 구간이 기준 위험을 정하고, 공통 시간의 양의 위험에서 각 구간의 비가 exp(βⱼ)를 정한다. 전체 비교가 직접 겹치지 않더라도 동일 시각에 양의 위험을 공유하는 구간들을 연결하면 비를 곱해 기준까지 복원할 수 있다. 기준과 분리된 성분은 그 성분의 모든 비율을 같은 배수로 바꾸고 해당 시각의 기저 위험을 그 역수로 바꿔도 자료가 같아 개별 상대효과를 정할 수 없다. 영위험 구간은 비를 제공하지 않는다. 모형이 식별된 범위에서 Sᵘ(t)=exp(−∫₀ᵗexp(βᵀzᵤ(s))dΛ₀(s))이며 이 식이 구간 정의에 따른 각 계획의 값을 준다. 이는 추정 대상과 불편식의 식별 결과다. 실제 치료 중단의 임상 인과성을 가정 없이 단정하지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/DiscontinuationRiskSets.lean) · 중복 경계와 분할, 추가 사건량 양성, 역확률 소거, 절단 구간 반례 및 망원 합, 무한시간 양의 하한 반례

[비공허성](../lean/BioProblems/Statements/DiscontinuationRiskSets.lean) · 임상 사건과 자발적 중단이 독립이고 각각 단위 지수분포일 때 추적 1까지 추가되는 평균 사건량은 (1−exp(−2))/2이다.

[수치·기호 검증 (SymPy)](../certificates/modeling-survival-distribution-functio-01111biom12845/verify.py) · 사건 측도 적분, 대안 경로의 가중치, 구간 길이, 위험과 생존의 미분 관계

[검증 인증서](../certificates/modeling-survival-distribution-functio-01111biom12845/certificate.json) · [등록 원본과 검증 범위](../problems/modeling-survival-distribution-functio-01111biom12845.json)

## 희귀 근육병 신약시험의 세 번 측정과 반응 판정 · [hierarchical-bayesian-modelling-diseas-13023020016637](https://bioproblems.org/api/problems/hierarchical-bayesian-modelling-diseas-13023020016637)

[Hierarchical Bayesian modelling of disease progression to inform clinical trial design in centronuclear myopathy](https://pmc.ncbi.nlm.nih.gov/articles/PMC7789189/) · PMC7789189 · Bayesian disease progression model, formulas a–c, Figs. 2–4 and Sample size computation · [인용 28회](https://europepmc.org/article/MED/33407688)

**완전 증명** · 기존 모형의 공동 꼬리 해석 반례와 오류 보정법

### 등록 질문과 범위

The clinical variability and genetic heterogeneity of these myopathies result in major challenges in clinical trial design.

개인별 베타 모형에서 무치료 예측과 3회 공동 꼬리 0.01 규칙, 지표에 따른 반응률 불변 주장과 12·24명 시험의 0.91 사후확률 및 5% 오류 보정을 판정한다.

a=μν, b=(1−μ)ν, logit(μ)=αᵢ+βᵢ(T+tⱼ)

### 결론

세 방문의 예측 꼬리확률을 동시에 비교하면 무치료 반응률이 지표와 무관하다는 주장은 일반적으로 틀린다. 개인별 예측분포를 반영해 임의 표본수에서 오탐률과 검정력을 정확하게 보정하는 식을 도출했다.

### 별도 수학 논증과 원문 대조

공개 수식 a–c의 로짓 평균과 양의 정밀도는 양의 베타 모수를 정한다. 점수를 양 끝 사이에서 선형 변환한 경우 정확히 0과 1인 관측에 양의 질량을 부여하려면 별도 원자 모형이 필요하다. 사후법칙이 존재한다고 하고 자연 경과의 미래 점수들은 환자 효과와 모수에 조건부 독립으로 둔다. 개선 방향을 위로 맞춰 각 방문의 조건부 생존확률을 곱하고 이 곱을 환자 이력에 따른 사후법칙으로 적분하면 그림 2의 공동 상측 꼬리 J다. 연속 점수의 특정 한 점 확률과 구분한다. 반응은 J<0.01이다.

모수가 알려져 있고 독립이면 각 방문의 꼬리 변환은 독립 표준 균일 변수다. 음의 로그를 취하면 세 단위 지수변수 합이며 두 번 합성곱으로 밀도 s²exp(−s)/2를 얻는다. 따라서 P(J<q)=q(1+L+L²/2), L=−log q다. q=0.01에서 L>4.6이므로 0.16보다 크다. 한 번 관측하면 q 자체다.

방문 세 번을 유지한 반례도 있다. 환자별 절편이 ±log 10을 반씩 갖고, 기울기가 0, 정밀도가 11이면 낮은 집단은 Beta(1,10), 높은 집단은 Beta(10,1)이다. 높은 집단에서 J는 해당 조건부 세 꼬리 곱의 절반 이상이다. 따라서 조건부 반응확률은 위 식의 q=0.02 값 이하다. 낮은 집단에서는 모든 관측이 1/2 이하면 높은 집단의 기여만으로 J≥(1023/1024)³/2이다. 한 번이라도 1/2를 넘을 확률은 합집합 부등식으로 3/1024 이하다. 두 집단 평균은 log 50<4를 써서 0.13+3/2048<0.16이다. 로그 경계는 지수 급수 25차 부분합과 26차부터의 기하급수 상계로 검증했다. 두 점 사후법칙을 좁은 연속 혼합으로 바꿔도 차이는 유지된다. 각 고정 절편에서 연속 점수이고 나머지 두 값을 고정하면 J가 세 번째 값에 관해 엄격히 감소하므로 문턱에 질량이 없다. 따라서 유계수렴으로 위 확률들이 연속이다.

무치료 공동 꼬리의 누적분포 G를 환자별로 계산하면 G(J)는 연속 귀무분포에서 균일하다. 원래의 판정 규칙을 유지할 때에는 각 환자의 실제 귀무 반응확률 pᵢ=Gᵢ(0.01−)를 쓴다. 독립이면 ∏(1−pᵢ+pᵢz)의 k차 계수가 정확히 k명 반응할 확률이다. 공유 효과가 있으면 조건부 곱을 먼저 만들고 혼합한다. 무작위 배정과 무관하게 남은 의존이 있다면 공동법칙에서 반응 수를 직접 집계한다. 대립 분포에도 같은 식을 적용한다. 공통 반응률과 Beta(a,b) 사전에서는 사후가 Beta(a+k,b+n−k)이며, 고정 또는 독립인 기준 반응률을 넘는 사후확률은 k에 따라 증가한다. 이웃 사후밀도비가 p/(1−p)의 양의 상수배이기 때문이다. 0.91을 처음 초과하는 k부터 귀무계수를 합하면 오탐률, 대립계수를 합하면 검정력이며 모수 사전평균이 assurance이다. 기각점이 없으면 0이다.

5% 이하를 보장하려면 귀무 상측합이 0.05 이하가 되는 가장 작은 k를 쓰고 정확히 맞추려면 남은 차이를 직전 경계 질량으로 나눈 확률만큼 그 경계에서도 기각한다. 경계 질량 0은 건너뛴다. 예를 들어 공통 반응률 1/2에서 비무작위 검정 크기는 2ⁿ 분의 정수이므로 12명·24명 모두 정확히 1/20이 될 수 없다. 원문의 91%는 특정 모의 설계에 대한 보정값이다. 원자료 사후표본 없이 그림 4의 개별 수치를 재현한 것은 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/RareTrialJointTail.lean) · 로짓 평균 범위, 베타 평균, 독립 꼬리 증폭과 혼합 상계의 엄격한 차이, 12명·24명 이산 경계

[비공허성](../lean/BioProblems/Statements/RareTrialJointTail.lean) · 독립인 세 베타 점수와 환자별 절편을 공유하는 두 베타 집단에서 같은 0.01 규칙이 각각 16% 초과와 16% 미만의 반응률을 준다.

[수치·기호 검증 (SymPy)](../certificates/hierarchical-bayesian-modelling-diseas-13023020016637/verify.py) · 꼬리분포 미분, 유리수 지수함수 경계, 두 표본수의 이항질량과 기각확률 도함수

[검증 인증서](../certificates/hierarchical-bayesian-modelling-diseas-13023020016637/certificate.json) · [등록 원본과 검증 범위](../problems/hierarchical-bayesian-modelling-diseas-13023020016637.json)

## 골다공증 항체 반복 투여와 골형성 감소 · [connecting-dots-linking-osteocyte-01002psp412013](https://bioproblems.org/api/problems/connecting-dots-linking-osteocyte-01002psp412013)

[Connecting the Dots: Linking Osteocyte Activity and Therapeutic Modulation of Sclerostin by Extending a Multiscale Systems Model](https://pmc.ncbi.nlm.nih.gov/articles/PMC4592532/) · PMC4592532 · Tables 1–3, Eqs. (2)–(7), Discussion and Fig. 4 · [인용 9회](https://europepmc.org/article/MED/26451332)

**부분 해결** · 약동학·약력학 연결식의 정상상태 감사

### 등록 질문과 범위

The model proposes relative contributions of the osteocyte to the RANKL pool, a major player in feedback signaling, and is used to explore hypotheses surrounding attenuation of anabolic activity after multiple doses of sclerostin mAbs, a phenomenon whose mechanism is poorly understood.

항체의 이중 소실과 골모세포에서 골세포로 가는 경로의 정상상태, 반복 투여 시 반응 감쇠와 RANKL 기여도의 식별 가능성을 따진다.

E=(SCLER/SCLERbaseline)^γ, OCY′=OB·FracOCY−koutOCY·OCY

### 결론

인쇄된 신호전달식과 골세포식이 초기 정상상태를 유지할 조건을 밝혔다. 전구세포 고갈과 회복이 반복 반응을 약화시킬 수 있지만 이 경로만으로 원인을 확정할 수 없다.

### 별도 수학 논증과 원문 대조

수식은 원문 XML에 연결된 그림 m11~m16과 대조했다. 식 (2)~(4)에서 양의 기저 농도일 때 SCLEREFF=1이고, H(r)=1+Er/(h+r)에서 r은 해당 거듭제곱, h는 EC50의 거듭제곱이다. 인쇄된 변화율 kᵢₙH(r)−kₒᵤₜ에 kᵢₙ=kₒᵤₜ=k를 적용하면 기저에서도 kE/(h+1)>0이다. 양의 E에서 평형을 의도한다면 예를 들어 정규화 전달량 z에 대해 z′=k[H(r)/H(1)−z]가 가능하다. 기저 z=1을 유지하고 일정 입력에서는 평형과의 차이가 exp(−kt)배로 준다. 이는 조건을 만족하는 한 보정식이며 실제 구현을 추정한 것이 아니다. 식 (6)~(7)에서 기저 OB=B, 골세포 C, 전환계수 f이면 Bf−BfC=0은 Bf>0에서 C=1을 요구한다. 일반 C>0에는 소실률 Bf/C가 필요하다.

표 1의 romosozumab 추정 9.93은 구간 0.777~1.03 밖이다. 표 각주대로 대칭이면 표시 양 끝의 중점은 0.9035다. 어느 칸이 잘못됐는지는 미확정이므로 원시 추정치로 대체하지 않았다. 선형과 포화 소실을 합한 CL·C+Vmax·C/(km+C)는 양의 모수에서 증가하며 농도당 소실은 감소한다. 따라서 이 수치의 불일치는 포화 정도에도 영향을 준다.

그림 4의 고갈 가설을 평가하기 위해 기저 전구세포량을 1로 정규화한다. 일정 자극 동안 평형 c<1로 향하는 잔여 비율을 a, 휴지기 동안 1로 향하는 잔여 비율을 b로 두면 일차 구획의 한 주기 사상은 F(x)=b[ax+(1−a)c]+1−b다. 0<a,b<1이면 F(1)<1이고 연속한 차이는 ab배로 줄어 유일 고정점 (1−b+b(1−a)c)/(1−ab)로 내려간다. 회복이 길면 b가 작아져 같은 고갈 뒤 회복량은 늘어난다. 회복이 완전하거나 c=1이면 초기 감소가 없다. 이는 가설의 충분 기전이며 실제 연결 모형의 유일한 설명은 아니다. 전체 RANKL 합만 알면 한 공급원을 늘리고 다른 공급원을 같은 양 줄여도 관측 합이 같다는 제약도 있다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/SclerostinTurnoverAudit.lean) · 인쇄식의 양의 드리프트와 보정 평형, 초기 골세포량 정규화, 반복 사상의 수축과 회복 순서, 표 1 수치 불일치

[비공허성](../lean/BioProblems/Statements/SclerostinTurnoverAudit.lean) · Emax와 반포화 항이 각각 1일 때 기저 자극은 1.5다. 합성과 소실 계수가 같아도 인쇄식의 기울기는 양수다.

[수치·기호 검증 (SymPy)](../certificates/connecting-dots-linking-osteocyte-01002psp412013/verify.py) · 보정식 미분과 상수 입력 해, 구간 중점과 여섯 모형의 정보 기준 비교

[검증 인증서](../certificates/connecting-dots-linking-osteocyte-01002psp412013/certificate.json) · [등록 원본과 검증 범위](../problems/connecting-dots-linking-osteocyte-01002psp412013.json)

### 문제 분해 (로드맵)

전체 골대사 모형의 연결 경로와 반복 투여 자료에서 각 기전의 기여도를 별도로 식별하는 문제는 남았다.

## 센티미터 크기 종양의 3차원 계산과 국소 오차 · [simulation-3d-centimeter-scale-omed2021104507](https://bioproblems.org/api/problems/simulation-3d-centimeter-scale-omed2021104507)

[Simulation of 3D centimeter-scale continuum tumor growth at sub-millimeter resolution via distributed computing](https://pmc.ncbi.nlm.nih.gov/articles/PMC8277490/) · PMC8277490 · Model architecture, Eqs. (1)–(2), subdomain conditions, Table 1, Figs. 4–7 · [인용 10회](https://europepmc.org/article/MED/34157612)

**부분 해결** · 기존 분산 종양 모사 기법의 분할 및 잔차 보정

### 등록 질문과 범위

While the work has proven useful to the study of small tumors and micro-metastases, a biologically-relevant simulation of cm-scale masses as would be typically detected and treated in patients has remained an elusive goal.

50 μm 해상도 256³·512³ 격자에서 분산 종양 모사의 가능성, 부분영역 중복·통신과 전체·표시 영역 잔차의 정확도 보장을 구분한다.

E(B)²=Σ_{p∈B}Σᵥ(Rₚᵥ−Lₚᵥ)²/card(B)

### 결론

센티미터 규모의 종양을 담는 분할 격자를 구성했다. 원문의 전체 교집합 조건으로는 중복 계산을 막을 수 없고, 표시 영역에서만 잔차를 재계산해도 전체 오차가 보장되지는 않는다.

### 별도 수학 논증과 원문 대조

셀 한 변이 0.05 mm이므로 부피는 0.000125 mm³이며 256³과 512³의 셀 기준 폭은 12.8, 25.6 mm다. 양쪽 끝을 격자점으로 해석해도 각 폭에서 0.05 mm만 줄어 10, 20 mm 종양을 담을 수 있다. 4×4×4 분할은 변 길이 64,128인 내부 큐브 64개를 만든다. 각 좌표를 변 길이로 나눈 몫 세 개가 소유자를 유일하게 정하고 나머지가 지역 좌표를 정한다. 내부 큐브 하나의 한 겹 경계 복사 비용은 (n+2)³−n³이다. 경계 복사본은 소유 집계에서 제외한다. 원문의 네 조건 중 전체 교집합 공집합은 세 블록 반례에서 부족하고 한 블록이면 비공집합 조건과 모순이다. 서로 다른 모든 쌍의 교집합이 공집합이라는 조건과 전체 덮개를 함께 쓰면 양쪽이 해결된다.

한 방향 d≠0으로만 보내는 내부 동기화 단계에서 위치 x의 정수 순서값 d·x는 x+d에서 d·d만큼 증가한다. 경계 투영도 남는 성분이 하나 이상인 경우 같은 순서를 따른다. 동일 단계의 역방향 수신을 짝지어야 하며 영벡터 자기 송신은 제거한다. 이 조건에서 유한 방향 그래프에는 순환이 없다. 다른 방향을 같은 단계에 섞거나 메시지 짝을 누락한 구현에는 이 증명을 적용할 수 없다.

식 (1)과 (2)의 제곱 잔차를 비교한다. 표시된 n점의 제곱평균을 r, 나머지 m점의 것을 s라 하면 전체는 w=(nr+ms)/(n+m)이다. 양쪽이 비어 있지 않을 때 w<r의 필요충분조건은 s<r이다. 잔차 2,0,0,0에서 첫 점만 보면 2, 전체는 1이다. 반대로 1,3에서는 첫 점의 1보다 전체 √5가 크다. 따라서 어느 한 방향으로만 오류가 커진다는 해석은 불가능하다. m=0이면 동일하고 n=0은 표시 영역 평균을 정의하지 않으므로 전체 기준 또는 별도 종료 검사가 필요하다. 어느 성분의 절댓값도 √(n+m)√w를 넘을 수 없고 한 점 집중에서 등호다. 이는 잔차에 관한 한계다. 실제 해 오차로 변환하려면 역연산자 안정성까지 필요하다. 논문이 제시한 167단계와 평균 시간의 곱은 약 2시간과 31.45시간으로 보고 규모와 맞는다. 해당 계산 장비로 원 시뮬레이션을 다시 실행하지는 않았다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumorBlockResidual.lean) · 잔차 차이와 방향의 필요충분조건, 극대 성분 하한, 분할 반례와 유일 소유권, 격자·경계층 크기와 고정 방향 통신의 순서

[비공허성](../lean/BioProblems/Statements/TumorBlockResidual.lean) · 세 부분영역 {0,1}, {1,2}, {2}의 전체 교집합은 비어도 첫 두 영역은 1에서 겹친다.

[수치·기호 검증 (SymPy)](../certificates/simulation-3d-centimeter-scale-omed2021104507/verify.py) · 양방향 잔차 반례, 두 해상도와 분할 크기, 단위 부피 및 보고 시간의 산술 대조

[검증 인증서](../certificates/simulation-3d-centimeter-scale-omed2021104507/certificate.json) · [등록 원본과 검증 범위](../problems/simulation-3d-centimeter-scale-omed2021104507.json)

### 문제 분해 (로드맵)

부분영역을 갱신하는 실제 다중격자 전체의 수렴 오차와 생물학적 변수의 정확도는 격자 구성만으로 확정되지 않는다.

## 전이 암세포의 혈관 진입과 포집 편향 · [intravchip-vascularized-perfused-micro-17585090ae8721](https://bioproblems.org/api/problems/intravchip-vascularized-perfused-micro-17585090ae8721)

[IntravChip: a vascularized and perfused microfluidic model of the primary tumor microenvironment to collect intravasated tumor cells](https://pmc.ncbi.nlm.nih.gov/articles/PMC13389255/) · PMC13389255 · Computer simulations for vessels and collection chamber, Results, Eq. for rcc, Fig. 1C · [인용 4회](https://europepmc.org/article/MED/42413554)

**부분 해결** · 모형 기반 측정 편향 및 역문제 분석

### 등록 질문과 범위

Hematogenous metastasis is initiated when tumor cells (TCs) intravasate into the vasculature, yet intravasation remains poorly understood because it is difficult to observe in vivo and intravasated TCs are challenging to isolate.

포집 반경과 입자 분포 경계, 크기·밀도별 선택 편향 및 포집된 암세포 수와 영상에서 원래 혈관 진입 기전을 구분할 수 있는지 묻는다.

rcc>√(9μQ/(2πg rcell²(ρcell−ρmedium))), Pcollection=Nsettled/Nenter

### 결론

암세포 침강과 체류 시간의 경계를 유도하고, 포집률이 세포 특성에 따라 달라지면 실제 혈관 진입 수와 영상 표본의 분포를 분리하기 어렵다는 조건을 증명했다.

### 별도 수학 논증과 원문 대조

결과 절의 반경식은 양의 챔버 높이 h, 단면적 A=πR², 양의 유량 Q에서 체류 시간 Ah/Q와 침강 시간 h/v를 비교한 식이다. 원문 가정의 속도 v=2gr²Δρ/(9μ)에서 Δρ는 세포와 배지 밀도 차다. v>0이면 h/v<Ah/Q와 Q<Av가 동치다. 따라서 R²>9μQ/(2πgr²Δρ)이다. 등호는 동일 시간으로 엄격 조건에서 제외한다. 반경 0 또는 밀도 차가 0 이하이면 양의 유량에서 하향 침강으로 조건을 만족할 수 없다. 유량 0에서는 유입 입자를 기준으로 한 관측 모델을 그대로 쓸 수 없다. 반경을 두 배로 하고 밀도 차를 4분의 1로 줄이면 경계는 그대로다. 이 식은 균일 체류 가정의 경계이며 그림 1C의 공간별 입자 추적 확률과 동일하지 않다.

계수식의 분모는 실제 유입 수이며 분모가 없으면 비율을 정의하지 않는다. 유형별 진입 수 nᵢ, 포집확률 pᵢ에서 평균 관측 수는 nᵢpᵢ다. 0<a≤pᵢ≤b이면 평균 관측 수를 b와 a로 나눈 값 사이에 nᵢ가 있고 연속 강도 해석에서는 양 끝이 실현된다. 이는 확률 표본의 신뢰구간이 아니다. 미지의 pᵢ에서는 관측 강도 하나로 진입 강도를 정할 수 없다. 실제 진입이 포아송이고 독립적으로 포집한다면 관측 생성함수는 exp(nᵢpᵢ(z−1))이므로 분포 전체도 반례에서 동일하다. 알려진 양의 pᵢ로는 역확률 보정이 가능하고 0이면 불가능하다.

두 유형 모두 존재할 때 첫 유형의 포집 비율이 진입 비율보다 높을 필요충분조건은 첫 유형의 포집확률이 더 큰 것이다. 따라서 그림 6의 H3K9me3 나노영역 반경 차이는 포집된 집단 간 차이를 보여 주지만 선택 이전에 이미 있던 차이와 동일 세포의 변화 비율을 결정하지 못한다. 수식 자체에는 별도 부호 오류를 발견하지 못했다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/IntravChipCaptureBound.lean) · 시간·반경 부등식의 동치, 부력과 등호 경계, 크기·밀도 상쇄, 관측 수 역산과 유형별 분포 왜곡

[비공허성](../lean/BioProblems/Statements/IntravChipCaptureBound.lean) · 100개의 절반과 200개의 4분의 1이 포집되면 같은 50개가 관측된다.

[수치·기호 검증 (SymPy)](../certificates/intravchip-vascularized-perfused-micro-17585090ae8721/verify.py) · 침강·체류 시간 비, 밀도와 크기 비례식, 가중치 복원과 지지집합 누락

[검증 인증서](../certificates/intravchip-vascularized-perfused-micro-17585090ae8721/certificate.json) · [등록 원본과 검증 범위](../problems/intravchip-vascularized-perfused-micro-17585090ae8721.json)

### 문제 분해 (로드맵)

크기·밀도별 실제 포집률과 영상 선택 과정, 혈관 진입 전후의 동일 세포 변화 및 기전은 미확정이다.
