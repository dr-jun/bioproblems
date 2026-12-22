# Track B 수리 검증 기록

판정은 등록된 질문의 범위에 따른다. 표본에서 얻은 모수 추정치와 모형의 수학적 성질을 구분한다. 인용 수는 조회 시점의 Europe PMC 집계다.

## 백신 임상시험에서 대리지표별 위험을 알아낼 조건 · [statistical-identifiability-surrogate-endpoi-0420200901380x](https://bioproblems.org/api/problems/statistical-identifiability-surrogate-endpoi-0420200901380x)

[Statistical identifiability and the surrogate endpoint problem, with application to vaccine trials](https://pmc.ncbi.nlm.nih.gov/articles/PMC3597127/) · PMC3597127 · §§2–3 Eqs. (4)–(9), Props. 1–3, Table 1 · [인용 41회](https://europepmc.org/article/MED/20105158)

**완전 증명** · 기존 정리의 재검증과 Table 1의 자유도 해석 보정이다. 저자가 미결로 남긴 추측으로 분류하지 않는다.

### 등록 질문과 범위

We show how different sets of assumptions affect the identifiability of these estimands; in particular, we depart from previous work by considering the consequences of relaxing the assumption of no individual treatment effects on Y before S is measured.

기준변수 W를 고정하고 J개 범주, CB 및 A1–2하에 조기 사건의 제한 없음·단조성·개인별 동일성, 종료 후 측정 A5–6 유무에 따른 네 위험 모두의 식별과 경계, 자유도 해석.

mⱼ=P(Y₁ᵀ=0,S₁=j), R₀ⱼ=P(Y₀=1|Y₀ᵀ=Y₁ᵀ=0,S₁=j), R₀ᵐⱼ=P(Y₀=1|Y₁ᵀ=0,S₁=j)

### 결론

조기 사건에 대한 단조성만으로도 위약군 주변 위험에 가중합 제약이 생긴다. 종료 후 측정까지 해도 두 범주 중 어느 쪽의 결합 위험도 고정되지 않는 경우가 있다.

### 별도 수학 논증

질량은 공통 배율을 허용한다. 조기 사건이 나면 최종 사건에도 포함된다. W를 고정하고 처치 시점 T 무사건과 S₁=j인 열의 질량을 mⱼ, 그 안의 처치 최종 사건 질량을 tⱼ라 쓴다. 나머지 열 *의 질량 h는 처치 조기 사건이다. 위약 T 무사건 총량 A와 위약 최종 무사건 총량 C도 관측된다. 각 열에서 위약 T 무사건을 a, 위약 최종 무사건을 c라 하고, 정규 열에서 위약 T 무사건이면서 처치 최종 사건인 양을 b라 놓는다. 가능한 표의 조건은 다음과 같다.

- 별표 열을 포함해 0 ≤ c ≤ a ≤ 열 크기, Σa=A, Σc=C.
- 정규 열에서 max(0,t−m+a) ≤ b ≤ min(t,a).
- 단조성 A3′이면 a★=0, A3이면 추가로 aⱼ=mⱼ이다. A5와 A6로 위약 무사건자 전원의 종료 후 지표가 복원되면 cⱼ는 관측된다. §2의 별표 규약과 A5의 등식을 그대로 적용하면 S₁c가 정규 범주이므로 c★=0이다. A5를 양쪽 지표가 정의된 사람에게만 적용하는 약한 해석에서는 종료 후 실제 범주별 총량을 gⱼ라 둘 때 cⱼ≤gⱼ, Σ(gⱼ−cⱼ)=c★가 정확한 조건이다. 단조성이면 두 해석이 일치한다.

충분성은 각 정규 열의 a 안에서 교집합 질량 x=max(0,b+c−a)를 택하여 x,c−x,b−x,a−b−c+x를 채우고 나머지 m−a를 t−b와 그 여집합으로 나누면 된다. 별표 열은 세 위약 범주 c★, a★−c★, h−a★로 나눈다. 약한 해석의 미지표자는 남은 종료 후 빈도에 맞춰 나눈다. 독립 배정으로 관측법칙이 재현된다. 따라서 네 위험의 가능한 값 전부는 각각 t/m, 1−c/m, b/a, 1−c/a이다. 분모가 0이면 해당 조건부 위험은 정의되지 않는다. 분모가 양수인 표만 남겨 임의 후보값 p를 대입한 선형 등식이나 부등식의 실현 여부를 검사하면 모든 J와 경계에서 좌표별·공동 식별을 결정할 수 있다. 특히 두 표에서 서로 다른 값의 존재는 중간 유리수로 분리하거나 다면체 꼭짓점의 비를 비교하면 된다. 분모가 0인 꼭짓점은 분자도 0이므로 양의 분모를 갖는 꼭짓점의 비들의 가중평균으로 충분하다.

### 원문 대조

제한이 없을 때 R₁ᵐ은 관측되고, 내부 여유가 있으면 별표 열로 질량을 옮겨 나머지 세 벡터를 각각 변화시킬 수 있다. 단조성이면 Σmⱼ(1−R₀ᵐⱼ)=C이므로 이 주변 위험의 자유도는 최대 J−1이다. 반대로 R₀의 가중치 aⱼ는 일반적으로 미관측이다. m=(6,6), t=(3,3), A=8, C=4에서 a=(a,8−a), c=(c,4−c)로 두면 (a,c)=(3,2) 근방에서 두 R₀의 미분행렬은 가역이다. 따라서 Proposition 2의 J−1과 J를 각 위험 벡터 자체의 독립 차원으로 읽으면 맞지 않는다. 개별 좌표의 미식별과 자유도는 다르다.

종료 후 측정으로 c=(2,2)를 고정해도 (a,b)=((3,5),(1,2))와 열을 맞바꾼 표가 모두 가능하다. Proposition 3의 ‘한 값’은 다른 미지수를 준 뒤 풀리는 제약을 의미할 수 있지만 특정 좌표의 점식별을 뜻할 수 없다. A3까지 가정하면 b=t, a=m이라 두 종류가 일치한다. A3만 있고 종료 후 측정이 없으면 c 분할의 불확실성은 남는다. 전체 표의 실현 조건은 J=1, 빈 열, 포화된 사건률, 단조성 위반으로 가능한 표가 없는 경우도 구분한다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/SurrogateRiskFibers.lean) · 범주별 결합 위험 구간과 양 끝의 실현, 교차표 채우기, 가중합, 두 범주의 반례와 조기 사건 동일성.

[비공허성](../lean/BioProblems/Statements/SurrogateRiskFibers.lean) · 총질량 6, 처치 사건 3, 위약 무사건 2인 범주에서 양쪽 조기 무사건 질량 3과 5가 모두 가능하다.

[수치·기호 검증 (SymPy)](../certificates/statistical-identifiability-surrogate-endpoi-0420200901380x/verify.py) · 동일한 종료 후 측정값을 내는 두 완전 자료표에서 네 결합 위험 좌표가 모두 달라짐을 계산하고 자유도를 야코비 행렬로 확인했다.

[검증 인증서](../certificates/statistical-identifiability-surrogate-endpoi-0420200901380x/certificate.json) · [등록 원본과 검증 범위](../problems/statistical-identifiability-surrogate-endpoi-0420200901380x.json)

## 복약 불이행과 결과 누락이 함께 있을 때의 효과 추정 · [identifiability-estimation-causal-effects-ra-0420200801120x](https://bioproblems.org/api/problems/identifiability-estimation-causal-effects-ra-0420200801120x)

[Identifiability and estimation of causal effects in randomized trials with noncompliance and completely nonignorable missing data](https://pmc.ncbi.nlm.nih.gov/articles/PMC3631588/) · PMC3631588 · §§2–3 Assumptions 1–8, Eqs. (1)–(2), Thms. 1–3 · [인용 20회](https://europepmc.org/article/MED/18759847)

**완전 증명** · 원래 질문인 식별 가능성 분류를 완결했다. 개별 정리의 반례는 분류의 일부다.

### 등록 질문과 범위

In this article, we first study parameter identifiability in randomized clinical trials with noncompliance and missing outcomes.

두 배정군, 이진 결과, 순응자 양의 비율, 이산 공변량, 세 누락 가정에서 관측분포에 의한 모수와 순응자 평균 효과의 식별. 주변 배제 제약과 조건부 제약을 구별하고 영확률을 포함한다.

δᵧ𝓏ᵤ=P(Y=y,R=1|Z=z,U=u), CACE=θ₁₁c−θ₁₀c

### 결론

논문에 명시된 집단 평균 배제 조건으로는 정리 2·3의 공변량별 모수가 유일하지 않다. 같은 관측법칙을 갖는 양의 확률 반례와 세 모형의 식별 판정법을 제시했다.

### 별도 수학 논증

독립 무작위 배정, 이진 결과, 단조적 순응을 가정한다. U는 항상 치료 a, 결코 치료하지 않음 n, 순응 c이다. 양쪽 배정에서 X=x별 실제 치료 분포를 보면 αₓₐ는 대조 배정 중 치료, αₓₙ은 치료 배정 중 비치료의 각 X 결합 확률이다. 나머지가 αₓc이다. X가 없으면 한 범주로 둔다. ωᵤ=Σₓαₓᵤ이다. 배정 양쪽이 양의 확률인 경우에 이 복원이 가능하다.

각 z,x,u의 결과 1 질량 f와 결과 0 질량 α−f를 둔다. 0≤f≤α이고 응답확률 ρ는 [0,1]이다. 각 관측 z,x,d에 대해 실제 치료 d를 만드는 u만 합산한다. 관측 결과 1, 0 질량은 각각 Σρ₁f와 Σρ₀(α−f)이다. 결측량은 전체에서 뺀다. 가정 6에서는 ρ를 결과별, 7에서는 결과와 배정별, 8에서는 결과·배정·순응형별로 둔다. 가정 4는 a,n 각각에 대해 Σₓf의 배정 간 동일성이다. 가정 5에서는 각 결과와 응답 조합 질량의 X 합도 양쪽에서 같아야 한다. X와 결과의 종속은 해당 z,u에 대해 fₓωᵤ≠αₓᵤΣₖfₖ인 x가 존재한다는 뜻이다.

이 유한 다항식 조건은 필요충분하다. 각 X,U에 대해 양쪽 잠재결과를 주어진 주변확률로 독립 결합하고 각각의 응답을 명시한 ρ로 생성한 뒤 독립 배정한다. 모든 관측칸과 가정이 복원된다. 따라서 같은 자료를 만족하는 조건식 두 벌에 목표값의 불일치를 추가하면 비식별의 정확한 판정식이다. 유한 표에서는 실폐체 양화사 제거로 결정된다. 순응자 평균 효과는 Σₓ(f₁ₓc−f₀ₓc)/ωc로 검사한다. 빈 형이나 빈 X칸의 조건부 모수는 정의되지 않는다. 배정 한쪽이 비면 α도 미지수로 남기고 관측된 쪽에만 조건을 건다. 가산 범주라면 절대수렴 합으로 같은 구성과 유일성 기준이 성립하며 유한 알고리즘 주장은 유한 표에 한한다.

### 정리 감사 및 보정

정리 1에서 a와 n은 단일형인 관측칸으로 분리된다. 가정 4와 6으로 반대편 응답 질량도 같아 혼합칸에서 빼면 c도 분리된다. 두 서로 다른 위험 p,q의 관측행 (pρ₁,(1−p)ρ₀) 등은 역응답률 벡터와 곱해 1이 된다. 행렬식은 (p−q)ρ₁ρ₀이다. 양의 응답률이면 역행렬로 유일 복원된다. 위험이 모두 같고 양의 응답률을 요구하면 평균 효과는 0이다. ρ₀=0을 허용하면 위험 1/4,1/3을 두 배로 하고 ρ₁을 1에서 1/2로 바꿔도 관측법칙은 같다. a,n은 1/4, c는 대조 1/4과 처치 1/3으로 택한다. 가정에 양의 응답률을 추가해야 이 반례가 제외된다.

정리 2·3에는 영확률이 필요 없는 반례가 있다. X는 공정한 이진 변수이고 세 형은 균등하며 서로 독립이다. X=0에서 a,n의 위험은 양쪽 배정 모두 1/5,1/4이고 c의 위험은 대조 1/3, 처치 2/5이다. X=1이면 각각 보수다. 두 번째 법칙은 대조 배정에서 n과 c의 두 위험만 X별로 맞바꾼다. 모든 형에서 X가 결과와 연관되며, n과 a의 주변 위험은 양쪽에서 1/2이다. 대조의 n,c는 실제 치료가 같아 관측법칙이 같다. 결과별 응답률을 3/4,1/2로 두면 가정 5와 8도 성립한다. 처치 배정만 2/3,1/3으로 바꿔도 가정 4와 7이 성립한다. c의 조건부 모수는 달라지지만 두 예의 평균 효과는 같다.

보정 정리로 a,n의 배제 제약을 X별로 강화하고 관측 지지와 응답률을 양수로 둔다. 가정 7은 배정별 순수칸에서 X에 따라 다른 두 위험으로 응답률을 복원한 뒤 혼합칸을 빼면 된다. 가정 8은 강화된 결합 배제로 순수칸의 결합 확률을 반대편에서 직접 빼고, 남은 c와 각 순수형에서 같은 역식을 쓴다. 이로써 원문이 요구한 X 연관성하에 모수가 유일하다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TrialComplianceFiber.lean) · 서로 다른 두 위험으로 응답률을 복원하는 역식, 혼합 비율 소거, 조건부 반례와 영응답 경계 반례.

[비공허성](../lean/BioProblems/Statements/TrialComplianceFiber.lean) · 반응률 3/4과 1/2에서 사건 위험 1/4인 집단의 세 관측 확률은 3/16, 3/8, 7/16이다.

[수치·기호 검증 (SymPy)](../certificates/identifiability-estimation-causal-effects-ra-0420200801120x/verify.py) · 두 누락 구조에서 각각 배정·공변량·치료·관측 결과의 24칸 전부를 비교하고 역식의 행렬식을 계산했다.

[검증 인증서](../certificates/identifiability-estimation-causal-effects-ra-0420200801120x/certificate.json) · [등록 원본과 검증 범위](../problems/identifiability-estimation-causal-effects-ra-0420200801120x.json)

## 당뇨약 시험에서 직접 비교와 간접 비교가 어긋나는 위치 · [network-meta-made-easy-86147122881461](https://bioproblems.org/api/problems/network-meta-made-easy-86147122881461)

[Network-meta analysis made easy: detection of inconsistency using factorial analysis-of-variance models](https://pmc.ncbi.nlm.nih.gov/articles/PMC4049370/) · PMC4049370 · Methods (1a)–(3), design detachment (4)–(5), Tables 4–6 · [인용 30회](https://europepmc.org/article/MED/24885590)

**완전 증명** · 기존 분석의 구조적 재검증 및 일반화다. 개별 임상시험의 관측값을 재적합하는 연구와 구별한다.

### 등록 질문과 범위

Potential inconsistency among different types of trial (designs) differing in the set of treatments tested is a major challenge, and application of procedures for detecting and locating inconsistency in trial networks is a key step in the conduct of such analyses.

임의 유한 시험 설계와 약제의 평균 대조에서 불일치 검출·위치 판정. 다군, 단절, 중복 연구, 분산 가정 및 15개 설계의 실제 비교 구조 포함.

ηₕᵢⱼ=αₕ+βₕᵢ+γⱼ+vₕⱼ+uₕᵢⱼ, y=η+e

### 결론

설계와 약제를 연결한 그래프에서 모든 폐경로의 대조 합이 0일 때만 일관된다. 당뇨약 15개 설계에는 독립 제약 7개가 있고 네 설계는 불일치 검정에 기여하지 않는다.

### 별도 수학 논증

식 (2a)에서 시험별 절편을 제거한 설계별 평균을 yₕⱼ라 하자. 고정된 설계·약제 상호작용이 필요 없는 경우 yₕⱼ=aₕ+gⱼ이다. 약제 정점에 g, 설계 정점에 −a를 놓고 설계에서 약제로 향하는 간선의 차를 y로 둔다. 임의 폐경로에서 방향에 따른 부호를 붙인 합은 소거된다. 역으로 각 연결 성분의 생성나무에서 출발점 값을 0으로 두고 경로합으로 정점 값을 부여한다. 나무 밖 간선 하나마다 생기는 기본 폐경로 합이 0이면 그 간선도 맞는다. 각 제약에는 고유한 비나무 간선이 있어 독립이다. 정점 V, 간선 E, 성분 c에서 자유도는 E−V+c이다. 다군 설계의 모든 쌍을 독립으로 세면 안 된다. 단일 약제나 고립 성분도 같은 공식에 들어간다.

불일치의 위치는 다음과 같이 판정한다. 기본 폐경로들을 열로 모은 C를 쓰면 r=Cᵀy이다. 의심 집합 S의 간선만 바꾸어 일관성을 회복할 필요충분조건은 r이 Cᵀ의 S열 공간에 속하는 것이다. 해당 열들의 계수가 그 집합을 분리할 때 사라지는 제약 수다. 임의 부분집합에 적용해 포함관계상 최소인 모든 설명을 얻는다. 다리 간선은 어떤 폐경로에도 없어서 기여가 0이다. 하나의 폐경로에서 어느 한 간선을 바꿔도 같은 잔차를 만들 수 있으므로 이상 원인의 유일성은 보장되지 않는다.

반복 연구의 독립 정규 오차는 가중 평균과 연구 내 잔차로 제곱합이 분해된다. 일반 양의 정부호 공분산 Σ에서는 설계행렬의 열공간으로 Σ⁻¹ 가중 사영한다. 영가설의 정규 분포에서 r의 공분산 CᵀΣC로 표준화한 제곱합은 자유도 E−V+c인 카이제곱 분포다. 설계를 떼어내면 확장된 모형의 사영공간 차원만큼 검정 자유도가 빠진다. 공분산이 특이면 분산 0인 방향에서 먼저 정확한 등식을 확인하고 나머지 양의 고유공간에서만 역을 취한다. 무작위 이질성을 넣으면 주변 공분산이 달라진다. 추정 공분산에 이 유한표본 분포를 그대로 부여할 수 없으므로 원문의 보정 검정과 고정효과 검정을 구별한다.

### 원문 대조

26개 시험에서 설계 15개, 약제 10개, 간선 31개가 한 성분이므로 31−25+1=7이다. 분리 순서에 따른 소실 차원은 (1,1,0,1,2,1,0,1,1,1,1,1,1,0,0)이다. 5번의 세 약제 비교는 두 방향을 제공한다. 표의 제외 표시와 일치한다. 원문은 고정효과 검정의 유의성과 무작위효과 검정의 비유의성을 구분한다. 식 (1)–(5)의 교차항에 부호 오류를 찾지 못했다. 이 결론은 비교 구조와 검출·위치 판정법에 관한 것이며 개별 약제의 우열을 판정하지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/DrugNetworkCycles.lean) · 임의 길이 경로의 망원합, 기준 약제와 가법 모형의 동치, 직교 오차 분해, 분리된 성분의 이동, 반복 관측의 가중 분해.

[비공허성](../lean/BioProblems/Statements/DrugNetworkCycles.lean) · 세 약제의 제곱 점수 예에서 0에서 2로 가는 대조가 4이며 두 관측치의 잔차제곱합이 2다.

[수치·기호 검증 (SymPy)](../certificates/network-meta-made-easy-86147122881461/verify.py) · Tables 4–6의 31개 설계·약제 조합에 대한 행렬 계수와 모든 설계 분리 자유도, 잔차 사영을 유리수로 검증했다.

[검증 인증서](../certificates/network-meta-made-easy-86147122881461/certificate.json) · [등록 원본과 검증 범위](../problems/network-meta-made-easy-86147122881461.json)

## 실크 코팅의 약물 방출 시간을 조절할 조건 · [electrophoretic-deposition-silk-fibroi-ctmat202103046](https://bioproblems.org/api/problems/electrophoretic-deposition-silk-fibroi-ctmat202103046)

[Electrophoretic deposition of silk fibroin coatings with pre-defined architecture to facilitate precise control over drug delivery](https://pmc.ncbi.nlm.nih.gov/articles/PMC8102429/) · PMC8102429 · Measurement of drug release profiles (1)–(3), Fig. 5a–j · [인용 18회](https://europepmc.org/article/MED/33997504)

**부분 해결** · 기존 방출 모형의 역문제와 단위 표기 감사다.

### 등록 질문과 범위

However, the design of coatings which allows for precise control over drug release kinetics is still a major challenge.

세 방출식과 농도에 따른 계수 변화, 90% 도달 시간, 최대 방출량과 공정 설계의 예측·재현성. 시간·백분율·적합 구간 경계를 포함한다.

−ln(1−Q)=aT+b, Q=c√T+d, Q=kTⁿ

### 결론

세 모형에서 목표 방출 시간의 역식을 구했다. 속도 계수가 농도에 선형으로 변해도 방출 시간은 비선형일 수 있다.

### 별도 수학 논증과 원문 대조

식 (1)의 Q를 본문에 적힌 퍼센트 수치 그대로 90으로 대입하면 로그 인수가 −89다. 분율 q=Q/100이면 −ln(1−q)가 정의된다. 이는 단위의 모호성이다. 저자가 실제 계산에 90을 사용했다는 증거는 없다. 식 (2)와 (3)도 백분율에서 분율로 바꾸면 c,d,k는 100으로 나누고 n은 보존한다.

증가하는 적합 구간에서 q=0.9 도달 시각은 (ln 10−b)/a, ((0.9−d)/c)², (0.9/k)^(1/n)이다. a,c,k,n>0이고 앞의 두 절편은 각각 ln 10과 0.9를 넘지 않아야 한다. 이미 목표 이상이면 최초 초과·도달 시간은 0이다. 상수식은 초기값으로 결정되고 감소식은 아래에서 위로 넘지 못한다. 지수가 음수이면 0에서 출발할 수 없고 로그식은 유한 시간에 100%가 되지 않는다. q를 탑재량 대비로 정의하면 Fig. 5g의 목표는 0.9q_max로 교체해야 한다. 이 경우 첫 분자는 −ln(1−0.9q_max)−b이다.

목표 시각 T에서 공정변수 x에 대해 a,b가 아핀 함수라면 (a₁T+b₁)x=ln 10−a₀T−b₀이다. 계수가 0이면 우변이 0일 때만 전부 가능하다. Higuchi도 T 대신 √T를 쓴 같은 일차식이다. 거듭제곱의 경우 ln k(x)+n(x)ln T=ln 0.9를 푼다. 양의 아핀 k와 아핀 n이면 좌변은 오목하고 k가 비상수면 엄격히 오목해 해는 최대 둘이다. 상수 k이면 일차식이다. 허용 농도와 적합 시간 범위 밖의 해를 제외한다. a=1+x,b=0이면 시간은 엄격히 볼록하다. 따라서 Fig. 5의 선형 회귀는 독립적인 경험적 근사다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/SilkReleaseInverse.lean) · 백분율의 정의역 반례, 자연로그 보정, 1차·Higuchi 도달식, 역수 시간의 엄격한 중점 부등식.

[비공허성](../lean/BioProblems/Statements/SilkReleaseInverse.lean) · 단위 속도와 영 절편에서 초기 분율은 0이고 90% 도달 시간은 양수다.

[수치·기호 검증 (SymPy)](../certificates/electrophoretic-deposition-silk-fibroi-ctmat202103046/verify.py) · 세 역식의 재대입, 미분과 단위 변환, 농도별 시간의 곡률을 검증했다.

[검증 인증서](../certificates/electrophoretic-deposition-silk-fibroi-ctmat202103046/certificate.json) · [등록 원본과 검증 범위](../problems/electrophoretic-deposition-silk-fibroi-ctmat202103046.json)

### 문제 분해 (로드맵)

농도·코팅 두께의 허용 범위에서 실제 최대량과 도달 시간의 동시 예측 오차, 독립 시편 내 재현성 및 적합 구간 외 방출 기전은 미해결이다.

## 침윤 세포의 경계 굴곡과 세포 간 장력 · [roughness-dynamics-proliferating-front-41598021866843](https://bioproblems.org/api/problems/roughness-dynamics-proliferating-front-41598021866843)

[Roughness and dynamics of proliferating cell fronts as a probe of cell-cell interactions](https://pmc.ncbi.nlm.nih.gov/articles/PMC8065107/) · PMC8065107 · Results (1)–(2), Fig. 4, Supplement §8 pp.11–12 · [인용 7회](https://europepmc.org/article/MED/33893343)

**부분 해결** · 본문 식 (2)와 보충자료의 모형 불일치를 교정했다. 실제 시뮬레이션 구현에 동일한 문제가 있었다고 단정하지 않는다.

### 등록 질문과 범위

Juxtacellular interactions play an essential but still not fully understood role in both normal tissue development and tumour invasion.

약물로 상호작용을 교란한 섬유아세포 전선의 모든 거리별 거칠기·속도, 세포 에너지 및 침윤 기전 추론을 구별한다. 원문과 부록의 단위와 부호를 독립 대조한다.

B(r)=⟨|u(z)−u(z+r)|²⟩, H=ΣK(A−A₀)²/2+ΣΓL⁰/2+ΣΛℓ

### 결론

본문에서 둘레의 지수가 0이면 수축력이 사라진다. 부록의 제곱항과 장력 부호를 복원했다. 모든 거리별 굴곡과 평균 속도가 같아도 경계의 모양은 다를 수 있다.

### 별도 수학 논증과 원문 대조

PMC의 수식에서 ΓL⁰/2는 길이와 무관하다. L⁰가 기준 둘레 기호라도 고정되면 같은 문제가 생긴다. 보충자료 §8의 Γ̄L̄²/2와 맞으려면 각 세포의 항은 ΓL²/2여야 한다. L=4에서 6으로 변할 때 Γ=2라면 해당 증가량이 0에서 20으로 바뀐다. 실제 둘레가 음수가 아닌 고정 면적 직사각형에서도 두 길이를 만들 수 있다. 보정식의 도함수는 ΓL이다.

선호 면적 r²와 양의 면적 탄성 K에 대해 길이는 r, 면적은 r², 에너지는 Kr⁴로 나눈다. 따라서 둘레 계수는 Γ/(Kr²)이다. 본문이 +Λℓ이고 부록은 −Λ̄ℓ̄이므로 Λ̄=−Λ/(Kr³)로 놓거나 한쪽 부호를 바꿔야 한다. 부록에서 대응하는 양의 스케일 인자만을 쓰면 단위 길이와 단위 계수에서 +1과 −1이 충돌한다. 개별 항의 항등식을 합하면 중복 없이 센 모든 접합면에 적용된다.

매 시점 평균 m(t)에서 경계 u를 2m(t)−u로 반사하면 평균은 보존되고 모든 쌍의 차이는 부호만 바뀐다. 따라서 모든 유효 거리에서 식 (1)이 같으며 시간별 평균으로 구하는 속도도 같다. 유효 쌍이 없으면 거칠기는 정의되지 않고 상수 경계면 반사가 원래 경계와 같다. 이 반례는 관측 요약량을 통한 모양 복원의 한계를 보인다. 두 궤적이 모두 같은 동역학의 해라는 가정은 쓰지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/FrontRoughnessForce.lean) · 무차원화와 장력 부호, 길이 변화에 따른 에너지 차이, 모든 유한 경계 표본의 중심 반사와 거리별 제곱차 보존.

[비공허성](../lean/BioProblems/Statements/FrontRoughnessForce.lean) · 단위 계수 예에서 둘레가 달라도 인쇄된 수축항은 같다. 제곱항은 서로 다르다.

[수치·기호 검증 (SymPy)](../certificates/roughness-dynamics-proliferating-front-41598021866843/verify.py) · 부록의 스케일링과 미분, 부호 반례, 서로 다른 여섯 점 전선의 모든 유효 거리와 평균 비교.

[검증 인증서](../certificates/roughness-dynamics-proliferating-front-41598021866843/certificate.json) · [등록 원본과 검증 범위](../problems/roughness-dynamics-proliferating-front-41598021866843.json)

### 문제 분해 (로드맵)

실제 약물별 접착·수축·분열을 분리한 동역학과 두 관찰 길이 영역의 인과 기전, 종양 침윤으로의 적용은 남는다.

## 소아 미다졸람 청소율의 체중 효과와 개인차 · [physiologically-based-population-pharm-101111cts70247](https://bioproblems.org/api/problems/physiologically-based-population-pharm-101111cts70247)

[Physiologically Based and Population Pharmacokinetic Modeling of Midazolam in Children With Obesity Using Real-World Data](https://pmc.ncbi.nlm.nih.gov/articles/PMC12075740/) · PMC12075740 · §2.2, Table 2, supplemental equations S1–S2 · [인용 4회](https://europepmc.org/article/MED/40364501)

**부분 해결** · 기존 집단 약동학 모형의 재검증이다. 약물 사용 지침을 도출하지 않는다.

### 등록 질문과 범위

Midazolam has been used as a sedative for hospitalized children on- and off-label; however, factors affecting interindividual variability (IIV) in observed clearance for this population are not fully understood and can result in extreme under- or overexposure.

모든 양의 체중에서 총체중 보정 2구획 모형의 절대·체중당 청소율과 노출의 개인차, 잠재변수와 실제 공변량 원인 규명. 임상 노출의 양극단 포함.

Pᵢⱼ=θⱼexp(ηᵢⱼ), Pᵢⱼ=θⱼ(Wᵢ/Wₛ)ᵝ, β_CL=3/4, β_V=1

### 결론

같은 개인차 배율에서 체중이 커지면 절대 청소율은 증가하고 체중당 청소율은 감소한다. 체중에 비례하는 입력의 총 노출은 체중의 1/4승에 비례한다.

### 별도 수학 논증과 원문 대조

§2.2와 보충 식 S1–S2를 함께 쓰면 u=(W/70)^(1/4)>0, r=exp η>0에서 CL=14.9u³r이다. 따라서 CL/W=14.9r/(70u)이다. 체중이 다른 사람의 절대 청소율을 비교할 때는 r의 비도 들어간다. 예를 들어 u를 두 배, r을 1/8로 하면 같은 청소율이다. 체중과 배율을 동시에 모르는 역문제에 해당한다. 개별 체중이 알려진 경우에는 정확한 청소율에서 배율이 결정된다.

선형 2구획에서 중심·말초 농도를 C와 P라 하자. 총 입력 D 이후 두 구획이 비면 −D=−(CL+Q)∫C+Q∫P, 0=Q∫C−Q∫P이므로 ∫C=D/CL이다. 양의 부피·교환율·청소율에서 동차 질량 행렬의 대각합은 음수, 행렬식은 CL·Q/(V₁V₂)>0이므로 무한 시간에서 잔량은 0이다. 정상 주기에서는 시작과 끝의 질량이 같으므로 한 주기에도 같다. 교환이 없고 중심에만 입력하면 단일 구획으로 직접 적분한다. 청소율 0일 때 유한 면적의 결론은 적용할 수 없다.

고정 총량의 노출은 u⁻³/r, 체중 비례 총량의 노출은 u/r에 비례한다. 표 2의 변이계수 185%는 분율 1.85이며, 로그정규 가정에서 ω²=ln(1+1.85²)이다. 표준편차 자체를 1.85로 두면 다른 모형이 된다. 식의 거듭제곱과 부호는 본문과 일치한다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/MidazolamMassScaling.lean) · 임의 양의 체중에서 정규화와 노출의 역수 관계, 청소율의 반대 순서, 두 구획 적분 수지.

[비공허성](../lean/BioProblems/Statements/MidazolamMassScaling.lean) · 기준 체중 70 kg, 개인차 배율 1에서 표 2의 청소율 14.9 L/h가 복원된다.

[수치·기호 검증 (SymPy)](../certificates/physiologically-based-population-pharm-101111cts70247/verify.py) · 두 구획 행렬의 안정성·역행렬과 총 노출, 로그정규 변이계수의 역변환을 확인했다.

[검증 인증서](../certificates/physiologically-based-population-pharm-101111cts70247/certificate.json) · [등록 원본과 검증 범위](../problems/physiologically-based-population-pharm-101111cts70247.json)

### 문제 분해 (로드맵)

관찰된 청소율 변이를 실제로 유발하는 공변량의 식별, 개인별 노출 극단과 관측·생리 기반 모형 간 차이의 설명은 남아 있다.
