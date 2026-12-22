# Track B 수리 검증 기록

판정은 등록된 질문의 범위에 따른다. 표본에서 얻은 모수 추정치와 모형의 수학적 성질을 구분한다. 인용 수는 조회 시점의 Europe PMC 또는 OpenAlex 집계다.

## 여러 임상시험 기관의 환자 모집 수 예측 · [patient-recruitment-forecasting-clinical-trial-241117393](https://bioproblems.org/api/problems/patient-recruitment-forecasting-clinical-trial-241117393)

[Patient recruitment forecasting in clinical trials using time-dependent Poisson-gamma model and homogeneity testing criteria](https://arxiv.org/abs/2411.17393) · 2411.17393 · §§2–4, Lemmas 1–2, E,S²,A,B and Poisson test · [인용 2회](https://openalex.org/W4404970350)

**완전 증명** · 기존 예측 모형 재검증 및 정확 분포·근사 등호 조건 도출

### 등록 질문과 범위

As the imperative to recruit vast numbers of patients across multiple clinical centres has become a major challenge, an accurate forecasting of patient recruitment is one of key factors for the operational success of clinical trials.

유한 기관의 독립 감마 모집률과 비음 시간 노출에서 모든 시점의 조건부·무조건부 모집 수 분포, 예측 오차, 일정 모집률 검정. 영노출과 동일 척도를 포함한다.

E=ΣmᵢRᵢ, S²=Σsᵢ²Rᵢ², A=E²/S², B=E/S²

### 결론

기관별 모집 수를 합친 정확한 예측분포와 오차 한계를 구했다. 단일 감마 근사는 모집에 기여하는 기관의 척도가 모두 같을 때만 정확하며, 한쪽 검정의 기각 실패만으로 반대 방향을 결론 낼 수 없다.

### 별도 수학 논증과 원문 대조

§§2–3의 모집률을 모수로 조건화한다. 각 기관의 독립 감마 확률변수에 대해 형상을 α>0, 율을 β>0라 한다. 관측된 과거 누적 노출 e와 모집 수 k의 우도에서 모집률 λ에 의존하는 부분은 λ^k exp(−eλ)다. 따라서 미래 예측에는 α+k, β+e를 쓴다. 아직 열지 않은 기관에는 원래 두 모수를 쓴다. 불가능한 관측에는 조건화하지 않는다. 이후 표기 α, β는 이렇게 정한 값이다.

시점까지의 미래 노출 Rᵢ는 개시 후의 비음 시간 함수 적분이다. 유한한 Rᵢ에 대해 xᵢ=Rᵢ/βᵢ, qᵢ=xᵢ/(1+xᵢ)라 두면 조건부 포아송 확률생성함수를 감마 밀도로 적분하고 독립성을 쓰면 G(z)=∏[1+xᵢ(1−z)]^(−αᵢ)이다. 따라서 p₀=∏(1+xᵢ)^(−αᵢ)이며, G′/G=Σ αᵢqᵢ/(1−qᵢz)를 0에서 전개하여 n pₙ=Σ_{j=1}ⁿ (Σᵢ αᵢqᵢ^j)p_{n−j}를 얻는다. 유한 기관에서 qᵢ<1이므로 급수는 1에서도 수렴한다. 정수 목표 m>0의 달성 시간 누적확률은 1−Σ_{n<m}pₙ이다. 목표가 이미 달성되면 1이다. 잔여 질량은 1−Σ_{n≤N}pₙ이므로 원하는 수준에 처음 이르는 누적합으로 분위수를 정한다. 수준 1은 양의 노출에서 유한 분위수를 갖지 않는다. 노출이 모두 0이거나 기관이 없으면 0명에 집중한다. 무작위 개시일은 달력에 조건화한 뒤 그 분포로 평균한다. 독립성은 이 조건에서 요구된다.

E=Σαᵢxᵢ, D=Σαᵢxᵢ²이면 평균 E, 분산 E+D다. E>0일 때 Lemma 1의 형상 E²/D와 율 E/D는 두 모멘트를 맞춘다. log G를 1에서 세 번 미분하면 단일 근사와의 차이는 2Σαᵢxᵢ(xᵢ−D/E)²이다. 양의 노출에서 척도가 같아야 사라지고 그 경우 곱 자체가 단일 인수로 합쳐진다. 위 두 기관의 0명 확률은 1/6과 (3/8)^(9/5)로 다르다. 근사임을 명시한 원문에는 이 차이 자체가 오식은 아니다. 근사 질량을 aₙ이라 하면 전체변동거리는 N까지의 절대차 합의 절반 이상이고 여기에 두 잔여 질량 합의 절반을 더한 값 이하이다. N을 늘리면 상하한의 차가 0으로 간다.

§4의 순수 포아송 검정에서는 독립 두 구간의 공통 율 아래 총수 n으로 조건화한다. 두 질량의 곱을 합의 질량으로 나누면 첫 수는 Bin(n,U₁/(U₁+U₂))다. 한 노출이 0이거나 n=0이면 비교 정보가 없고 두 노출이 모두 0이면 양의 합은 불가능하다. 양쪽 포함 꼬리 합은 1에 관측점 질량을 더한 값이다. 동일 노출에 각 1명이면 양쪽 모두 3/4다. 실제 첫 율이 두 배여도 합 2에서 이 결과의 확률은 4/9이다. 따라서 상측 0.1 기준을 넘으면 더 작다고 판정하는 문구는 성립하지 않는다. 각 방향은 해당 꼬리로만 기각하며 양측 총수준 α를 원하면 각 α/2를 적용한다. 이산 꼬리의 기각확률은 그 수준 이하이므로 합집합도 α 이하다. 두 방향 모두 미기각이면 보류한다. 시간 함수를 자료에서 추정한 뒤 대입한 예측까지 모수 불확실성이 자동 반영되는 것은 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/RecruitmentGammaForecast.lean) · 두 기관의 3차 차이 인수분해와 등호 조건, 모멘트 일치, 노출비와 대조 분산, 양쪽 꼬리 및 방향 판정 반례

[비공허성](../lean/BioProblems/Statements/RecruitmentGammaForecast.lean) · 형상이 각각 1이고 노출을 율 모수로 나눈 값이 1, 2인 두 기관과 영노출 경계를 사용했다.

[수치·기호 검증 (SymPy)](../certificates/patient-recruitment-forecasting-clinical-trial-241117393/verify.py) · 정확한 확률생성함수 전개 0~10명과 재귀 비교, 0명 확률 반례와 잔여 질량

[검증 인증서](../certificates/patient-recruitment-forecasting-clinical-trial-241117393/certificate.json) · [등록 원본과 검증 범위](../problems/patient-recruitment-forecasting-clinical-trial-241117393.json)

## 흑색종 시험에서 과거 자료의 가중치 선택 · [eliciting-prior-information-clinical-trials-240619346](https://bioproblems.org/api/problems/eliciting-prior-information-clinical-trials-240619346)

[Eliciting prior information from clinical trials via calibrated Bayes factor](https://arxiv.org/abs/2406.19346) · 2406.19346 · §§2–3, Selection criterion, Algorithm 1, Binomial appendix · [인용 7회](https://openalex.org/W4409088665)

**완전 증명** · 기존 알고리즘의 기호 오류 교정 및 사전분포 선택 문제 분석

### 등록 질문과 범위

Although various strategies exist for its determination, eliciting the prior distribution of the weight parameter according to a full Bayesian approach remains a challenge.

양의 베타 형상 모수, 정규화 가능한 사전분포, 유한 격자에서 관측·복제 베이즈 인자에 따른 가중치 사전분포 선택. 동점·빈 후보·자료 충돌과 완전 베이지안 해석 포함.

BF₀ᵢ=mᵢ(y)/m₀(y), scoreᵢ=1{Sᵢ>1/2}Sᵢ1{log BFobs∈HPDI}log BFobs

### 결론

가중치 후보를 고르는 규칙에서 모든 점수가 0이어도 양의 번호가 반환되는 반례를 구했다. 기준 후보를 포함한 선택 규칙과 사전에 정한 후보 확률을 갱신하는 완전 베이지안 해법을 각각 도출했다.

### 별도 수학 논증과 원문 대조

§2의 과거 우도를 L₀, 현재 우도를 L이라 쓰자. δ∈[0,1]에서 C(δ)=∫L₀(θ)^δ π₀(dθ)로 두고 Pδ(dθ)=L₀(θ)^δ π₀(dθ)/C(δ)로 정규화한다. 0승은 자료를 제외한다. 후보 i의 베타 측도를 Bᵢ, M(δ)=∫L dPδ라 두면 mᵢ=∫M dBᵢ다. 양의 유한 정규화 상수를 가정하며 영측도 예외는 무관하다. 원문의 지표 방향은 mᵢ/m₀이다. 후보별 사후 결합분포는 L Pδ Bᵢ/mᵢ이다. 관측 전 정한 후보 확률 ρᵢ를 포함하면 사후 후보 질량은 ρᵢmᵢ/Σρⱼmⱼ이며 예측도 각 사후예측의 같은 가중합이다. 이는 비음 적분의 순서를 바꿔 결합분포를 정규화한 결과다. 양의 mᵢ에서 원하는 사후 가중치에 반비례 보정을 하여 ρᵢ를 만들 수 있으므로 자료만으로 유일한 초기 가중치를 정할 수 없다. 이는 비유일성 증명이며 사후에 사전확률을 정하라는 절차가 아니다.

§3과 Algorithm 1의 유한 복제 K>0에서는 양의 log BF 개수/K를 S로 쓴다. 밀도구간의 계산 규칙은 고정한다. 예를 들어 유한 경험분포의 질량 c∈(0,1]를 포함하는 최단 닫힌 구간은 정렬된 ⌈Kc⌉개 연속점 양 끝 중에서 폭이 최소인 쌍이다. 더 긴 창은 안으로 줄일 수 있다. 폭 동점은 왼쪽 우선으로 정한다. 이 경험 규칙과 연속 밀도 상위집합은 다를 수 있다. 어느 규칙에서나 점수가 양수일 필요충분조건은 S>1/2, 관측값의 구간 포함, 관측 log BF>0이다.

정의식의 argmax가 1부터 M까지의 번호라면 그 값이 양수인지로 기준 후보 복귀를 정할 수 없다. 과거 이항 1/2 성공, 기저 Beta(p,p), p>0이면 Pδ는 Beta(p+δ,p+δ)다. 새 1명의 두 결과는 어느 δ에서도 각각 1/2이므로 모든 복제와 관측의 log BF가 0이다. 그래도 비어 있지 않은 대안 격자는 양의 번호를 돌려준다. 교정은 번호 0에 점수 0을 두고 전체 최대점 중 최소 번호를 선택하는 것이다. 유한 비공집합에서 존재하며 양의 점수가 없을 때에만 0이다. 빈 대안 격자, S=1/2, 구간 밖, 음의 관측값도 처리한다. K=0이나 정의되지 않은 로그비는 채점 불능이다. 완전 베이지안 혼합에서는 증거 0인 후보의 질량은 0이고 총증거 0일 때 사후법칙 자체가 없다. 같은 현재 자료로 한 후보를 선택한 뒤 갱신하는 규칙은 일반적으로 위 사후혼합과 다르다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/BorrowingGridDecision.lean) · 양의 점수 필요충분조건, 유한 격자 최대값 존재, 기준 후보 복귀와 동점 반례, 대칭 예측과 혼합 정규화

[비공허성](../lean/BioProblems/Statements/BorrowingGridDecision.lean) · 과거 2명 중 1명 반응, 대칭 베타 사전분포, 새 환자 1명인 경우 모든 예측확률이 1/2이다.

[수치·기호 검증 (SymPy)](../certificates/eliciting-prior-information-clinical-trials-240619346/verify.py) · 세 베타 밀도 적분, 엄격한 경계와 동점, 혼합 확률

[검증 인증서](../certificates/eliciting-prior-information-clinical-trials-240619346/certificate.json) · [등록 원본과 검증 범위](../problems/eliciting-prior-information-clinical-trials-240619346.json)

## 심혈관 신약시험의 승산과 기저 특성 보정 · [covariate-adjustment-win-odds-251114292](https://bioproblems.org/api/problems/covariate-adjustment-win-odds-251114292)

[Covariate Adjustment for the Win Odds: Application to Cardiovascular Outcomes Trials](https://arxiv.org/abs/2511.14292) · 2511.14292 · §2, CPI, EstEqPIM, NuStand, NuAug, §2 inference · [인용 4회](https://openalex.org/W4417210263)

**완전 증명** · 기존 추정 정리 재검증과 연결함수·구간 해석 보완

### 등록 질문과 범위

Covariate adjustment can enhance precision and power in clinical trials, yet its application to the win odds remains unclear.

독립 무작위 두 군의 반점 동률 규칙, 표준화와 보강 추정의 관계, 일치성과 효율성 및 추론. 빈 군·완전 승리·분리와 오지정 포함.

θ=ν/(1−ν), ν̂_aug=ν̂_direct+H̄_all−H̄_cross

### 결론

순서쌍의 치료 점수식이 두 추정값을 정확히 일치시키는 조건을 도출했다. 올바른 조건부 모형은 최소 분산을 달성한다. 잘못 지정하면 일치성은 유지될 수 있어도 정밀도 개선은 자동 보장되지 않는다.

### 별도 수학 논증과 원문 대조

§2에서 독립 무작위 배정 표본을 취하고 π=P(A=1)∈(0,1)이라 한다. 첫 관측을 대조, 둘째를 치료로 놓고 승리 점수 K는 동률에 1/2, 역순에 1−K를 준다. 원문이 정의한 관측 결과 비교 규칙에 대한 추정이다. 미관측 사건 시간을 복원한다는 가정은 없다. 비교 한쪽을 평균한 함수를 μ₀(y)=E[K(y,Y₁)], μ₁(y)=E[K(Y₀,y)]로 두면 양쪽 평균은 ν다.

유한 적합 해에서 예측의 역순 합이 1이면 EstEqPIM의 치료 성분은 군내 항이 0이고 군간 잔차합의 두 배다. 두 군이 모두 있을 때 NuStand와 NuAug의 차는 부호를 제외하면 군간 평균 잔차이므로 그 성분이 0일 때에만 일치한다. 이는 무가중 추정 방정식에 관한 결과다. 로짓만 가능하다는 해석을 다른 무가중 대칭 연결까지 넓히면 반례가 있다. 공변량이 일정한 대조 1명과 치료 4명의 3승 1패에서 h(t)=1/2+t를 쓰고 효과를 1/4로 두면 모든 확률은 내부에 있고 양쪽 점수가 0이다. 반면 베르누이 우도 점수를 모든 자료에서 같은 상수배의 무가중 식으로 만들려면 h′/[h(1−h)]가 상수여야 한다. 적분하고 h(0)=1/2를 쓰면 척도만 다른 로짓이다.

고정된 유계 함수 H의 행·열 평균을 h₀,h₁, 총평균을 m이라 하고 dⱼ=hⱼ−m으로 둔다. 무작위 배정으로 전체와 교차 평균의 극한이 모두 m이다. 전체 쌍의 1차 투영은 d₀+d₁이다. 군간 잔차 K−H의 합을 n(n−1)로 나눈 뒤 같은 방식으로 센 군간 쌍 비율로 나눠 전개하면 전체 추정량의 영향함수는 다음과 같다.

D = d₀(X)+d₁(X)+(1−A)[μ₀(Y)−ν−d₀(X)]/(1−π)+A[μ₁(Y)−ν−d₁(X)]/π.

실제로 각 커널에서 전체 평균과 두 조건부 중심 평균을 빼면 어느 한 관측으로 조건화해도 평균이 0이다. 따라서 잔여 이중합 분산에는 두 지표를 모두 공유하는 O(n²)쌍만 남아 정규화 후 O(n⁻²)이다. 분모는 π(1−π)>0으로 수렴하며 비율 미분의 분모 항이 군별 중심화를 준다. 독립 표본 중심극한정리를 적용하면 √n 오차의 극한 분산은 E[D²]이다. 매끄러운 유한 차원 적합에서 유한한 √n 일치 해와 근방 적분가능 미분 상계가 있으면 H의 모수 미분도 전체와 교차에서 같은 극한을 가져 플러그인 1차 항은 0이다. 로짓에서는 충분한 공변량 2차 적률, 유한 고립 해와 비특이 점수 미분 아래 같은 투영과 평균값 전개로 이 조건이 성립한다. 빈 군이나 완전 분리에서는 유한 적합 해를 주장하지 않는다. 두 군이 있으면 직접 비교는 여전히 정의된다.

H*가 조건부 승리 점수이면 dⱼ*=E[μⱼ(Y)∣X,A=j]−ν다. 이때 D*는 X의 중심 함수와 각 군 내 조건부 평균 0인 두 잔차의 합이다. 무작위 시험 분포의 점수는 기저 분포 점수와 각 군 조건부 점수의 합이다. D*와 기저 점수의 내적은 두 독립 기저 분포 중 하나씩 미분한 합이고, 각 군 점수와의 내적은 역배정 확률이 그 군 확률과 소거되어 해당 결과 분포 미분이다. 독립 배정 확률이 미지여도 그 점수와 직교한다. 따라서 접공간 안에서 모든 경로 미분을 나타내는 효율 영향함수다. Δⱼ=dⱼ−dⱼ*라 하면 D−D*=(A−π)[Δ₀/(1−π)−Δ₁/π]는 D*와 직교한다. 추가 분산은 대괄호 제곱 평균에 π(1−π)를 곱한 값이며 등호 조건까지 얻는다. 기저가 무관한데 행 평균만 달라지는 H를 쓰면 직접 추정보다 나빠진다.

행과 열을 표본 평균으로 바꾼 D의 표본 제곱 평균은 일치한다. 고정 유계 커널의 조건부 표본 평균 오차 제곱 기댓값이 군 크기의 역수 차수이고 위 적합 조건에서는 대입 오차도 제곱평균에서 사라진다. 내부 ν와 양의 분산에서는 델타 방법에 따라 ν 추정 표준오차를 ν(1−ν)로 나눈 뒤 로그 척도 구간을 지수 변환한다. 확률 척도 구간 [0.9,1.1]을 그대로 승산에 넣으면 음수가 되므로 [0,1]과 먼저 교차하고 1은 +∞로 해석한다. 빈 교차는 공집합이다. ν=0,1은 0과 +∞, 전부 동률이면 1이다. 경계나 분산 0에서는 비퇴화 정규 검정을 적용할 수 없다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/WinOddsCalibration.lean) · 순서 반전, 유한 합의 보정 항등식, 승산 단조성, 경계 반례와 추가 분산의 비음성

[비공허성](../lean/BioProblems/Statements/WinOddsCalibration.lean) · 치료군과 대조군의 쌍에서 세 번 승리와 한 번 패배, 확률 경계를 넘는 구간을 사용했다.

[수치·기호 검증 (SymPy)](../certificates/covariate-adjustment-win-odds-251114292/verify.py) · 무게 없는 항등 연결 예시, 델타 방법 미분, 투영 분산과 구간 반례

[검증 인증서](../certificates/covariate-adjustment-win-odds-251114292/certificate.json) · [등록 원본과 검증 범위](../problems/covariate-adjustment-win-odds-251114292.json)

## 폐암 가상시험에서 두 KRAS 억제제의 반응 비교 · [virtual-clinical-trial-simulations-01002psp412661](https://bioproblems.org/api/problems/virtual-clinical-trial-simulations-01002psp412661)

[Virtual clinical trial simulations for a novel KRASG12C inhibitor (ASP2453) in non-small cell lung cancer](https://pmc.ncbi.nlm.nih.gov/articles/PMC8376128/) · PMC8376128 · Methods, pharmacokinetics and RAS cycling, virtual population PW, Table 3 and Fig. 6 · [인용 15회](https://europepmc.org/article/MED/34043291)

**부분 해결** · 가상 임상시험 모형의 식별 가능성 분석

### 등록 질문과 범위

Although preclinical data suggested impressive efficacy, it remains unclear whether ASP2453 will show more favorable clinical response compared to more advanced competitors, such as AMG 510.

종양 크기 선별 후 환자 분포 보정과 6주 반응, 노출 및 결합 상수의 영향, 대조약 보정으로 실제 임상 비교가 결정되는지 평가한다.

PWᵢ=fdataᵢ/fvcᵢ, k_synth=RAS_SS k_deg V₂

### 결론

가상 환자 분포 보정이 가능한 정확한 조건을 구했다. 분포를 맞춰도 두 약제의 실제 폐암 반응 순위는 결정되지 않는다.

### 별도 수학 논증과 원문 대조

Methods의 각 구간에서 목표 질량 a, 가상 질량 b가 양이면 개인 가중치 a/b의 구간 합은 a다. a=0이면 가중치 0을 주며 양쪽이 0인 구간은 제외한다. b=0<a이면 어떠한 유한 가중치도 불가능하다. 구간별 통계는 따라서 정확히 맞지만 구간 내부의 조건부 분포는 그대로다. 표 3의 22개 임상 관측과 가상 빈도로 이를 확인했다. 본문의 균일 20% 폭 표현은 표의 첫 0~30%와 일치하지 않아 실제 분류는 표를 따른다. 200명 재표집의 경험분포와 가중분포도 구별한다.

구획별 수송은 합에서 상쇄되고 흡수 손실·소실·결합이 남는다. 돌연변이 RAS 세 형태의 양 합 M은 합성 s와 공통 분해 d 아래 M′=s−dM이다. 상수 d>0이면 M=s/d+(M₀−s/d)exp(−dt), d=0이면 M₀+st다. 결합항은 순간적으로 자유 표적과 약물 노출 및 속도상수의 곱에만 의존한다. 속도상수와 노출을 서로 역비례로 바꾸면 이 항은 같지만 나머지 동역학까지 같다는 뜻은 아니다. 대조약 반응 분포를 고정해도 다른 약의 조건부 반응 확률을 바꿀 수 있으므로 그 분포만으로 실제 두 약의 우열을 증명할 수 없다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/KrasVirtualReweighting.lean) · 유한 분포 재가중, 지지집합 누락 반례, 세포 내 총량과 약동학 구획 합, 노출과 결합의 곱

[비공허성](../lean/BioProblems/Statements/KrasVirtualReweighting.lean) · 목표 비율 227/1000과 가상 비율 335/1000, 목표만 양인 빈 구간을 비교했다.

[수치·기호 검증 (SymPy)](../certificates/virtual-clinical-trial-simulations-01002psp412661/verify.py) · 표 3의 임상 22건과 가상 빈도, 분포 정규화, 수송항 소거

[검증 인증서](../certificates/virtual-clinical-trial-simulations-01002psp412661/certificate.json) · [등록 원본과 검증 범위](../problems/virtual-clinical-trial-simulations-01002psp412661.json)

### 문제 분해 (로드맵)

약물별 전체 경로와 6주 반응 순위의 불확실성, 실제 환자에서의 비교 우월성은 남아 있다.

## 폐암 항체치료의 농도 기준과 청소율 변화 · [killing-fly-sledgehammer-atezolizumab-01002psp413063](https://bioproblems.org/api/problems/killing-fly-sledgehammer-atezolizumab-01002psp413063)

[Killing a fly with a sledgehammer: Atezolizumab exposure in real-world lung cancer patients](https://pmc.ncbi.nlm.nih.gov/articles/PMC10681534/) · PMC10681534 · PK Methods, time-varying CL, Results Table 2, Figs. 1–3 · [인용 7회](https://europepmc.org/article/MED/38011601)

**부분 해결** · 약동학 식 재검증과 본문·보충표 교차 감사

### 등록 질문과 범위

The extent to which patients could be overexposed with the standard 1200 mg q3w dosing remains unknown.

표준 일정의 27명 첫 주기 최저농도와 기준 6 μg/mL 초과 정도, 시간 가변 청소율의 절반 변화, 후속 농도 및 실제 과다노출 해석을 구분한다.

CL(t)=CLini exp(−Tmax t^γ/(T50^γ+t^γ))

### 결론

보충표의 27명 첫 주기 모형 최저농도는 기준의 6.61~22.46배였다. 청소율 변화의 T50은 로그 척도 중점이며 농도 기준 초과만으로 독성을 판정할 수 없다.

### 별도 수학 논증과 원문 대조

Methods의 양의 초기 청소율 C와 T50=T>0, γ>0에서 변화율 r=t^γ/(T^γ+t^γ)는 0부터 1 미만까지 단조 증가한다. CL=C exp(−br)에서 T의 값은 C와 극한 C exp(−b)의 기하평균이다. b=log 4이면 C/2로, 산술 중점 5C/8과 다르다. b≠0이면 산술 중점은 두 끝의 내부이므로 p=−log((1+exp(−b))/2)/b∈(0,1)이며 유일한 시점은 T[p/(1−p)]^(1/γ)이다. b=0이면 모든 시점에서 같다.

표 S2의 모형 예측 첫 최저농도는 39.66~134.76 μg/mL, 중앙값 78.81, 평균 약 78.30이다. 6 μg/mL에 도달하는 예측 시간은 48.92~136.63일, 중앙값 82.65일이다. 그림 1 뒤의 두 극단 사례 순서는 보충표와 반대이며 그림 3 설명에는 같은 사례 표기가 반복된다. 따라서 수치 순서는 보충표를 기준으로 복원했다. 측정 검체 40+51=91을 27명으로 나누면 약 3.37개이므로 본문의 평균 3.7과 맞지 않는다. 관측 검체와 모형 출력을 구별해야 한다. 6은 표적 결합 관련 기준이며 안전성 상한으로 검증된 수치가 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/AtezolizumabClearanceClock.lean) · 기하평균 항등식, 산술평균 반례, 시간 역변환, 범위와 극값 순서 및 검체 수 대조

[비공허성](../lean/BioProblems/Statements/AtezolizumabClearanceClock.lean) · 최솟값 39.66, 기준 6과 최대 로그 변화 log 4의 반례를 사용했다.

[수치·기호 검증 (SymPy)](../certificates/killing-fly-sledgehammer-atezolizumab-01002psp413063/verify.py) · 보충표 S2의 27개 농도와 도달 시간, 평균·중앙값·범위, 로그와 산술 중점 차이

[검증 인증서](../certificates/killing-fly-sledgehammer-atezolizumab-01002psp413063/certificate.json) · [등록 원본과 검증 범위](../problems/killing-fly-sledgehammer-atezolizumab-01002psp413063.json)

### 문제 분해 (로드맵)

전체 주기의 개별 실제 노출과 과다노출에 따른 임상 영향은 첫 주기 예측이나 표적 농도만으로 확정되지 않는다.

## 신약 임상시험 성공률의 시기별 변화 · [dynamic-clinical-trial-success-41467025645522](https://bioproblems.org/api/problems/dynamic-clinical-trial-success-41467025645522)

[Dynamic clinical trial success rates for drugs in the 21st century](https://pmc.ncbi.nlm.nih.gov/articles/PMC12572394/) · PMC12572394 · §§2.1–2.2 rate definitions, Fig. 2a–b and Source Data · [인용 13회](https://europepmc.org/article/MED/41162353)

**완전 증명** · 출판 지표 전수 재검증 및 서로 다른 모집단의 식별 한계

### 등록 질문과 범위

In clinical drug development, two fundamental questions must be addressed: what is the success rate of drugs in clinical trial; how does such rate change over time.

원논문 15개 시간창에서 프로그램과 분자 각각의 3단계 비율·전체 곱과 변화, 실제 동일 진입 집단의 승인 확률 해석. 분모 0, 반올림, 미결정 처리 포함.

Pᵢ=Sᵢ/(Sᵢ+Fᵢ), OSR=P₁P₂P₃

### 결론

논문이 정의한 15개 시간창의 두 종류 전체 성공률을 모두 검증했다. 양쪽 모두 저점 뒤 반등했지만 마지막 두 구간에서는 하락했다. 단계별 주변비율로 동일 진입 집단의 승인 확률은 식별되지 않는다.

### 별도 수학 논증과 원문 대조

§§2.1–2.2는 더 높은 단계로의 진입을 성공으로 세며 중간 단계 누락과 2년간 새 시험이 없는 경우를 분류 규칙으로 처리한다. 성공 s, 실패 f일 때 결정된 건만 사용한 단계율은 s/(s+f)다. 둘 다 0이면 비율과 이를 쓰는 곱은 정의되지 않는다. 미결정 u개까지 포함하면 분모가 양일 때 최종 비율은 s/(s+f+u)부터 (s+u)/(s+f+u)까지의 이산 격자다. 양 끝은 전부 실패와 전부 성공에서 달성된다. 세 단계가 비음이므로 각각의 하한과 상한을 곱하면 반드시 전체 곱을 감싼다.

그림 2 원자료 B:I의 5~19행을 1만분율 정수로 옮겼다. 표시값마다 반 단위의 닫힌 오차 한계를 적용하면 30개 모두 단계율 곱 범위와 전체율 범위가 교차한다. 따라서 표시 정밀도에서 모순이 없다. 모든 창에서 2상 비율이 세 단계 중 최저이며 분자 단위의 전체율이 프로그램 단위보다 높다. 프로그램은 2001~09년 13.72%, 2010~18년 최저 4.81%, 2013~21년 5.47% 이후 5.32%, 4.93%다. 분자는 첫 창 24.37%, 2009~17년 최저 9.94%, 2013~21년 12.98% 이후 12.69%, 11.31%다. 저점 이후의 반등과 가장 최근 연속 상승은 구분해야 한다. 인접 창은 겹치므로 독립 반복으로 취급하지 않는다.

동일 집단이 n→a→b→c로 누락 없이 이어지고 모든 분모가 양수이면 곱은 c/n이다. 중도에 0명이 되면 이후 단계율은 정의되지 않지만 그 집단에서 더 승인될 수 있는 수는 0이다. 반대로 한 창에서 1상 A,B 중 A만 진급하고 2상 A,C 중 A만 진급하며 3상 A,D 중 하나만 승인된다고 하자. C,D는 이전 창 진입자다. A가 승인되면 최초 둘 중 1/2, D가 승인되면 0인데 세 비율은 모두 1/2로 같다. 이로써 공개 창별 지표와 변화 및 그 해석을 판정했다. 등록된 모든 시험의 원시 분류를 새로 수행했다는 의미는 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TrialWindowProduct.lean) · 연결된 집단의 곱 소거, 비율 비교, 시간 변화 분해, 미결정 범위, 양수 반올림 구간, 미연결 반례

[비공허성](../lean/BioProblems/Statements/TrialWindowProduct.lean) · 단계마다 성공과 실패가 하나인 예에서 곱은 1/8이나 최초 두 프로그램의 실제 승인 비율은 0 또는 1/2가 가능하다.

[수치·기호 검증 (SymPy)](../certificates/dynamic-clinical-trial-success-41467025645522/verify.py) · 그림 2 원자료 15행의 두 단위별 곱 범위 30개, 극값·상대 순위·마지막 두 구간의 변화 전수 확인

[검증 인증서](../certificates/dynamic-clinical-trial-success-41467025645522/certificate.json) · [등록 원본과 검증 범위](../problems/dynamic-clinical-trial-success-41467025645522.json)

## 유방암 치료 비교에서 생존자 선택 편향 보정 · [estimating-treatment-observational-stu-101002cjs11317](https://bioproblems.org/api/problems/estimating-treatment-observational-stu-101002cjs11317)

[Estimating treatment effects in observational studies with both prevalent and incident cohorts](https://pmc.ncbi.nlm.nih.gov/articles/PMC5646711/) · PMC5646711 · §§2–3, Eqs. (1)–(7), Theorems 1–2 · [인용 6회](https://europepmc.org/article/MED/29056817)

**부분 해결** · 기존 추정식과 검정 해석의 부분 재검증

### 등록 질문과 범위

However, utilizing such data to derive valid inference poses two major challenges: the data from a prevalent cohort are not random samples of the target population, and there may be substantial differences in the baseline characteristics of patients between treatment arms, which influences the decisions about treatment selection in both…

신규·기존 환자 혼합 표본의 선택, 기저 불균형 보정과 비례위험 모수 추론. 길이 편향 특례, 검정 및 점근 분포 포함.

λ=λ₀exp(αZ+g(e)), R₂(t)={j:Wⱼ≤t≤Yⱼ}, w(t)=∫₀ᵗ S_c(u)du

### 결론

생존자 선별로 변하는 치료 배정 오즈와 보정식을 구했다. 공변량 평균이 같아도 분포가 다른 반례로 균형 검정의 한계를 확인하고 위험집합 표기와 합산 인덱스를 바로잡았다.

### 별도 수학 논증과 원문 대조

§2의 모집단 치료 성향을 e(x), 치료군별 선택 확률을 r₁(x),r₀(x)라 하면 베이즈 공식으로 표본 오즈는 모집단 오즈의 r₁/r₀배다. 둘 다 양수일 때 역선택 가중으로 원복한다. 한 군의 지지가 없으면 두 군의 차이를 그 층에서 복원할 수 없다. 식 (5)의 지연 진입에서는 W≤t≤Y인 사람만 포함한다. 독립 지연 진입과 조건부 독립 검열 아래 사건 순간의 위험 가중치를 exp(αZ+βe)로 두면 공통 기저위험은 소거되고 위험 가중평균을 뺀 공변량의 조건부 평균은 0이다. 비어 있는 집합에서 사건을 가정하지 않는다.

정상 발생률과 독립 잔여 검열 아래 생존기간 t인 사람이 들어와 사건까지 관측될 측도 인자는 가능한 진입 연령에 대해 검열 생존확률을 적분한 w(t)=∫₀ᵗ S_c(t−u)du이다. 따라서 관측 사건에 한해 w(t)>0에서 그 역수를 곱하면 모집단 적분이 공통 상수배로 복구된다. 식 (6)의 두 번째 합에서 j를 더하면서 잔차의 Z와 X에 i를 남겨 두면 치료값 0,1과 성향 1/2인 같은 가중치 두 항도 합이 0이 되지 않는다. 잔차도 j로 맞춰야 한다. 식 (7) 두 번째 합의 R₁은 앞서 신규 환자에만 정의되었다. 이 항은 기존 환자 중 Ỹⱼ≥t를 만족하는 집합에서 δ̃ⱼ/w(Ỹⱼ)로 가중해야 같은 모집단 적분을 얻는다. 여기에 진입 절단을 다시 적용하면 위 적분의 상한이 달라진다. 이 논증은 모집단 비율의 중심화이며 표본의 임의 비율이 정확히 불편하다는 주장은 아니다.

§3의 평균 모형만으로는 ζ=0이 조건부 독립과 동치일 수 없다. 성향을 일정하게 둔 위 두 분포에서 평균은 같지만 2를 중심으로 한 두 번째 모멘트는 1과 0이다. 교정된 귀무가설은 식별 가능한 평균 모형에서 조건부 평균의 일치다. 분포 균형이라면 모든 유리수 문턱의 지시함수 조건부 평균이 같아야 하며, 분포함수의 우연속성으로 이는 충분하기도 하다. 다변량에서는 유리 좌표 하방 직사각형을 쓴다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PrevalentTrialScore.lean) · 선택 오즈 이동, 역확률 보정, 위험집합 중심화, 인덱스 반례와 교정, 평균 균형의 반례

[비공허성](../lean/BioProblems/Statements/PrevalentTrialScore.lean) · 두 군의 공변량이 각각 1과 3을 반씩 갖거나 2에 집중하면 평균은 2로 같다.

[수치·기호 검증 (SymPy)](../certificates/estimating-treatment-observational-stu-101002cjs11317/verify.py) · 지연 진입의 닫힌 경계, 가중합 소거, 동일 평균과 다른 2차 모멘트

[검증 인증서](../certificates/estimating-treatment-observational-stu-101002cjs11317/certificate.json) · [등록 원본과 검증 범위](../problems/estimating-treatment-observational-stu-101002cjs11317.json)

### 문제 분해 (로드맵)

추정한 검열 가중치의 영향과 부록의 전체 정칙조건에서 결합 추정량의 유일성·일치성·공분산 및 검정의 극한 분포가 남았다.
