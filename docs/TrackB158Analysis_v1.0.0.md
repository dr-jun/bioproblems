# Track B 수리 검증 기록

판정은 등록된 질문의 범위에 따른다. 표본에서 얻은 모수 추정치와 모형의 수학적 성질을 구분한다. 인용 수는 조회 시점의 Europe PMC 또는 OpenAlex 집계다.

## 종양 억제 단백질 p53의 진동과 세포 운명 · [oscillations-p53-akt-network-nalpone0004407](https://bioproblems.org/api/problems/oscillations-p53-akt-network-nalpone0004407)

[Oscillations of the p53-Akt network: implications on cell survival and death](https://pmc.ncbi.nlm.nih.gov/articles/PMC2634840/) · PMC2634840 · Table 1 rates v₁₁–v₁₅, Figs. 1B, 2–5, 7 and inline equation e001 · [인용 54회](https://europepmc.org/article/MED/19197384)

**부분 해결** · 그림 5의 기존 계산 재검증과 진폭 효과의 범위 보정

### 등록 질문과 범위

Intracellular protein levels of p53 and MDM2 have been shown to oscillate in response to ionizing radiation (IR), but the physiological significance of these oscillations remains unclear.

전리방사선 반응에서 같은 평균을 가진 진동과 상수 입력이 표적 발현, 전환 경계와 세포 운명에 미치는 영향을 진폭·주기·유한 펄스 조건을 포함해 검토한다.

p(t)=M+A sin(2πt/P), v₁₁=k₁₁p⁴/(j₁₁⁴+p⁴), j₁₁=2

### 결론

표적 단백질의 최고·최저 농도 평균이 진폭에 따라 커지는 현상을 그림 5C의 고정 조건에서 증명했다. 같은 그림 설명에 언급된 범위 중 평균 2 µM, 진폭 0.1 µM에서는 방향이 반대다.

### 별도 수학 논증과 원문 대조

표 1과 그림 5 직전 문단의 표적 모형을 m′=kH(p)−am, Y′=gm−bY로 쓰자. H(p)=p⁴/(16+p⁴), (k,a,g,b)=(0.006,0.01,0.02,0.0054)이다. 그림의 단순 모형은 v₁₂를 제외한다. 두 입력에 같은 상수 기저항을 더하더라도 비교에서는 소거된다. 시간 단위는 분으로 맞추고 M≥A≥0, P>0으로 둔다.

주기 입력에 대한 두 해의 차이는 지수항과, a=b일 때에는 시간에 지수항을 곱한 항으로 감쇠한다. 유일한 끌개인 주기해는 과거 전 구간에서 H(M+A sin(2π(t−s)/P))에 kgK(s)를 곱한 적분이다. s>0에서 K(s)=(exp(−as)−exp(−bs))/(b−a)>0이고 같은 분해율이면 s exp(−as)이다. 적분값 ∫K=1/(ab)이고 한 주기 평균은 kg·평균(H)/(ab)라서 주기에 무관하다. 그림 5B의 통계량은 시간 평균과 달리 최고·최저 농도의 산술평균이다.

H″=64p²(48−5p⁴)/(16+p⁴)³이다. M=0.5, A≤0.5이면 내부에서 양수다. 고정된 모든 t에서 주기해 Y(t,A)는 A에 대해 엄격히 볼록하다. 두 입력 진폭의 사인 항이 서로 다른 s의 집합이 양의 측도를 갖고 응답 핵이 양수이기 때문이다. 반주기 이동은 A의 부호 반전과 같아서 A>0이면 Y(t,A)+Y(t+P/2,A)>2Y(t,0)이다. t를 최저점으로 잡으면 최저 L(A)와 최고 U(A)의 합도 2Y₀보다 크다. 여기서 Y₀는 상수 입력의 응답이다.

0<A<B≤0.5이면 볼록성으로 B Y(t,A)≤(B−A)Y₀+A Y(t,B). 양변의 최댓값, 최솟값을 각각 취해 더하면 A[U(B)+L(B)−2Y₀]≥B[U(A)+L(A)−2Y₀]이다. 따라서 그림에서 사용한 통계량 자체가 엄격히 증가한다. A=0은 앞의 반주기 비교가 처리한다. M=2, 0<A≤0.1에서는 p≥1.9이고 곡률은 엄격히 음수다. −Y에 같은 증명을 적용하면 최고·최저 평균도 시간 평균도 감소한다. P=4시간을 그대로 쓸 수 있다. 그림 설명의 다른 조건에서도 비슷한 경향이 있었다는 문장을 전 범위 단조성으로 일반화할 수 없다는 뜻이다. 그림에 실제로 표시된 고정 조건과 모순되지 않는다.

같은 시작값에서 유한 시간 T의 차이는 위 적분을 0에서 T까지 자르고 H(M)을 뺀 식이다. 위상에 따라 끝부분의 기여가 달라진다. 주기해 대비 초기 오차는 ΔY(0)exp(−bT)+gΔm(0)K(T)다. 1,200분 시점의 효과와 그림 7의 전환은 주기해 부등식에서 곧바로 따라오지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/AktTargetOscillation.lean) · 주기 평균의 대수적 평형식, 양의 응답 핵, 곡률 부호와 포화 반례, 점별 볼록성 부등식에서 최고·최저 평균의 엄격한 순서로 넘어가는 단계

[비공허성](../lean/BioProblems/Statements/AktTargetOscillation.lean) · 동일한 양의 전사·번역·분해율에 평균 0.5와 진폭 0.5를 쓰면 입력은 0과 1 사이에 있다. 평균 2와 진폭 0.1도 음수 입력이 없다.

[수치·기호 검증 (SymPy)](../certificates/oscillations-p53-akt-network-nalpone0004407/verify.py) · 힐 함수의 1·2계 도함수, 두 분해율의 응답 핵과 일치 극한 및 평균 이득

[검증 인증서](../certificates/oscillations-p53-akt-network-nalpone0004407/certificate.json) · [등록 원본과 검증 범위](../problems/oscillations-p53-akt-network-nalpone0004407.json)

### 문제 분해 (로드맵)

완전한 여덟 변수계에서 조사량에 따른 진동 발생 영역과 유인 영역 경계, 세네 번의 펄스 후 세포 사멸 전환의 의존성을 판정해야 한다.

## 췌장암 환자 종양과 이식·오가노이드 모델의 유전체 일치도 · [whole-genomes-define-concordance-nalpcbi1006596](https://bioproblems.org/api/problems/whole-genomes-define-concordance-nalpcbi1006596)

[Whole genomes define concordance of matched primary, xenograft, and organoid models of pancreas cancer](https://pmc.ncbi.nlm.nih.gov/articles/PMC6328084/) · PMC6328084 · Copy number variation, Ranking concordance or discordance between models and chromosome-specific concordance · [인용 51회](https://europepmc.org/article/MED/30629588)

**부분 해결** · 점수 정의의 모호성 해소와 기존 결과의 조건부 검증

### 등록 질문과 범위

We found that polyploidy presented a major challenge when assessing copy number changes; however, ploidy-corrected copy number states suggest good agreement between donor-model pairs.

배수성 보정 전후의 복제수 일치, 겹치지 않는 구간과 0.25 경계, 염색체와 전체 유전체 및 세 표본의 일치도를 판정한다.

G=I/(T+X−C), 일치 기준 abs(imean₁/ploidy₁−imean₂/ploidy₂)≤0.25

### 결론

복제수 차이 0.25 경계를 포함하는 판정식과 전체 유전체 집계식을 증명했다. 원문의 ‘either’가 뜻하는 집합에 따라 같은 자료가 1 또는 1/3로 평가된다. 세 표본 사이의 두 일치는 나머지 한 쌍의 일치를 보장하지 않는다.

### 별도 수학 논증과 원문 대조

표본별 정의 영역의 모든 끝점으로 유전체를 나누고 겹침이 없는 각 조각의 염기 수만큼 가중한다. 양의 배수성 p,q와 복제수 x,y에 대해 일치 조건은 4|xq−yp|≤pq이다. 각 표본에서 복제수와 배수성을 같은 양의 배율로 바꾸면 변하지 않는다. 원 복제수 2와 4는 다르지만 배수성이 2와 4이면 보정 후 같다. 반대로 같은 복제수 2도 배수성이 2와 4이면 차이가 1/2이다. 배수성 0이나 미정 값에는 이 판정을 적용할 수 없다.

두 영역의 길이를 T,X, 교집합을 O, 합집합을 U=T+X−O라 하자. 두 값이 다 있는 일치 길이 I는 0≤I≤O이다. Methods의 C를 둘 중 한 곳 이상에서 정의된 길이 U로 읽으면 분모는 O이고 G=I/O다. 이 경우 G=1이어도 누락이 있을 수 있다. 원문의 전체 영역 재현을 요구하면 C=O로 명시해 G=I/U를 쓴다. O>0이면 G=(I/O)(O/U)다. O=0<U이면 조건부 점수는 미정이고 전체 점수는 0이다. U=0이면 둘 다 미정이다. T=X=2, O=I=1이 두 답이 갈리는 반례다. 원 연구의 실제 프로그램이 어느 쪽인지 단정하지 않는다.

염색체별 분모 D를 정한 후 전체는 ΣI/ΣD로 구한다. 분모가 0인 항은 합산에서 기여가 없다. 전체 분모가 양수일 때 D 가중평균이므로 그림 7B에서 보고한 전체 0.8 이상과 일부 염색체 0.4 이하가 공존할 수 있다. 세 표본을 쌍별로 비교할 때 공통 구간의 두 차이가 각각 1/4 이하이면 남은 차이는 1/2 이하이며 이 한계가 달성된다. 세 쌍이 동시에 일치하려면 세 값의 범위가 1/4 이하여야 한다. 서로 다른 관측 영역에서 계산한 두 점수만으로 공통 영역의 결론도 정해지지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/OrganoidPloidyConcordance.lean) · 양의 배수성에서 분모 제거, 개별 배율 불변성, 비교 가능 영역과 전체 영역 사이의 계수, 세 표본의 날카로운 오차 한계와 반례

[비공허성](../lean/BioProblems/Statements/OrganoidPloidyConcordance.lean) · 정의된 염기 수가 각각 2개이고 함께 정의된 1개만 일치하는 두 구간, 배수성이 4이고 복제수가 4·5·6인 세 표본을 사용했다.

[수치·기호 검증 (SymPy)](../certificates/whole-genomes-define-concordance-nalpcbi1006596/verify.py) · 교차곱, 두 분모의 항등식, 경계에서의 비추이성과 단순평균 반례

[검증 인증서](../certificates/whole-genomes-define-concordance-nalpcbi1006596/certificate.json) · [등록 원본과 검증 범위](../problems/whole-genomes-define-concordance-nalpcbi1006596.json)

### 문제 분해 (로드맵)

원자료에서 정의된 염기 구간과 배수성 해를 대조해 논문의 개별 환자·모델별 점수와 보정 전후의 결론을 재계산해야 한다.

## 암 유전자 변이와 생존 차이를 판별하는 로그순위 검정 · [accurate-computation-survival-statisti-nalpcbi1004071](https://bioproblems.org/api/problems/accurate-computation-survival-statisti-nalpcbi1004071)

[Accurate computation of survival statistics in genome-wide studies](https://pmc.ncbi.nlm.nih.gov/articles/PMC4423942/) · PMC4423942 · Eq. (1), Exact and approximate log-rank distribution, TCGA cancer data, Fig. S6 · [인용 22회](https://europepmc.org/article/MED/25950620)

**완전 증명** · 기존 순열검정의 수학적 재검증과 0 경계 보정

### 등록 질문과 범위

A key challenge in genomics is to identify genetic variants that distinguish patients with different survival time following diagnosis or treatment.

원문의 고정 검열 순서와 균일한 집단 표지 순열에서 양측 확률을 모든 유효 크기와 경계에서 구하고 근사오차 및 희귀 변이 판정의 한계를 검증한다.

Vₜ=Σⱼ≤ₜ cⱼ(xⱼ−(n₁−Σᵢ<ⱼxᵢ)/(n−j+1)), Pr(abs(Vₙ)≥abs(v))

### 결론

고정된 검열 순서에서 어떤 표본 크기와 변이 빈도에도 보수적인 생존 차이 검정을 구성했다. 통계량이 0일 때 논문처럼 양쪽 꼬리를 더하면 4/3이 되는 반례가 있다. 중복 확률을 빼면 정확히 1이다.

### 별도 수학 논증과 원문 대조

원문의 통계적 질문은 주어진 변이 표지마다 진단·치료 후 생존 차이의 유의성을 판단하는 것이다. 식 (1)의 가정대로 동률 없는 고정 순서, 검열 벡터 c, n≥1, 변이 보유 수 0≤m≤n을 둔다. 귀무가설은 m개의 1이 있는 표지 벡터가 균일하게 선택된다는 것이다. 그룹에 따라 검열 과정이 달라 이 교환 가능성이 깨지면 이 귀무분포를 적용할 수 없다.

Pₜ(r,z)는 t번째까지 1이 r개이며 점수가 z 이하인 결합확률, Q는 z 이상인 결합확률이다. 처음에는 r=0에서만 점수 0에 질량 1이다. t<n에서 pᵣ=(m−r)/(n−t), c=cₜ₊₁라 놓자. 다음 표지가 1일 조건부 확률은 남은 자리 중 1의 비율 pᵣ이다. 직전 개수가 r인 경우와 r−1인 경우는 서로 배타적이므로 Pₜ₊₁(r,z)=(1−pᵣ)Pₜ(r,z+c pᵣ)+pᵣ₋₁Pₜ(r−1,z−c(1−pᵣ₋₁))이며 Q도 같은 이동을 따른다. 직전 상태가 max(0,m−n+t)부터 min(t,m)까지의 정수 범위 밖이면 해당 항은 생략한다. 이는 매 단계 정확한 귀납을 주고 마지막에는 r=m뿐이다. 검열된 위치에서도 남은 표지 수는 갱신된다.

관측값 v가 0이 아니면 p=Pₙ(m,−|v|)+Qₙ(m,|v|)다. v=0이면 두 사건의 교집합이 V=0이므로 그 질량을 빼거나 바로 1을 반환한다. 예를 들어 n=3, m=1, c=(0,1,1)에서 1의 위치별 점수는 0, 1/2, −1/2이며 첫 경우 인쇄식은 4/3이다. m=0이나 n, 또는 유효 사건이 없을 때도 답은 1이다. 원문 아래첨자 합의 시작 전 표지는 0으로 둔다. 동률 자료를 임의로 정렬하는 것은 원문의 가정에 포함되지 않는다.

유의수준 α에서 p≤α인 표지가 있으면 그중 절댓값이 가장 작은 점수를 택한다. 기각 집합은 그 점수 이상의 양측 꼬리에 들어가므로 확률이 α 이하이다. 비어 있어도 같다. 따라서 검사할 변이가 N≥1개이면 각각 α/N 이하인 변이를 선택하는 방법은 변이 간 독립성 없이도 합집합 부등식으로 하나 이상 오탐할 확률을 α 이하로 제어한다. 자료 누락 시에는 각 변이에 해당하는 관측자 순서와 m을 다시 정한다.

희귀 표지에서는 정규근사가 실패할 수 있다. n=10, m=1이고 첫 위치만 사건인 예에서 변이 보유자가 그 위치일 확률은 1/10이다. 점수 9/10의 분산 표준화 제곱은 9이고 정확한 양측 확률은 1/10이다. 표준정규 Z에서는 지수 모멘트 E exp(3Z)=exp(9/2)에 마르코프 부등식과 대칭성을 쓰면 Pr(|Z|≥3)≤2exp(−9/2)<1/20이다. 따라서 5% 근사 검정은 이 귀무모형에서 최소 10%를 기각한다. 일반 n>2에서도 같은 구성은 정확히 1/n과 표준화 제곱 n−1을 준다.

근사 검정에서는 ε>0, d=(1+ε)^(−1/n)로 두고 0과 dᵏ, 0≤k≤⌈m log(n)/(−log d)⌉를 쓴다. 양의 정확한 결합확률은 적어도 1/조합(n,m)≥n^(−m)이다. 각 단계에서 직전 두 계단함수의 불연속점을 이동해 합치고 추정값을 1로 상한 처리한 뒤 가장 가까운 위쪽 격자값으로 올린다. 0은 보존한다. 아래쪽 꼬리는 점프에서 오른쪽 값, 위쪽은 왼쪽 값을 사용한다. 따라서 인쇄된 ‘가장 큰 z’가 열린 구간에서 존재하지 않아도 경계값과 포함 여부로 표현된다.

정확값 pₜ와 근삿값 Rₜ가 dᵗRₜ≤pₜ≤Rₜ이면 비음수 계수의 합산 전후에 같은 부등식이 성립한다. 합산값이 1을 넘을 때도 정확값은 1 이하이다. 올림은 최대 1/d배이고 양의 정확값은 격자의 최저점 이상이므로 다음 단계에서 지수만 1 늘어난다. 따라서 마지막 두 꼬리의 합을 1로 제한한 결과는 p와 (1+ε)p 사이에 있다. v=0은 직접 처리한다. 이 상계가 기준 이하이면 해당 변이를 유의한 후보로 선택하고 하계가 기준보다 크면 제외하며 나머지는 정확한 재귀로 결정한다. 근사 자체의 보수성과 정확한 결정을 구별한다.

유리수 계산에는 e=min(ε,1), d=1−e/(2n)를 대신 써도 된다. 베르누이 부등식으로 dⁿ≥1−e/2≥1/(1+e)이다. 각 단조함수는 0 외에 O(1+nm log(n)/e)개의 값만 가지고 단계·개수 쌍은 O(n(m+1))개다. 임계점은 분모가 n!을 나누는 유리수의 합이고 격자값의 비트 수도 지수와 d의 비트 수에 선형으로 제한된다. 그러므로 이동·병합·올림은 입력 길이와 1/e의 다항시간에 가능하다. ε=0일 때에는 압축 없는 정확한 계산만 적용하며 다항시간을 주장하지 않는다.

TCGA 난소암에서 본문에 보고된 BRCA2와 NCOA3의 상한은 각각 0.004와 0.001이다. 이는 개별 검정 결과다. 전체 탐색의 유의성은 적용한 보정 기준에 따라 달라진다. 증명 범위는 관측 코호트가 입력되었을 때의 변이 판별법과 오차 보장이다. 환자 원자료를 재분석하거나 인과적 생존 효과를 확인한 결과로 해석하지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PermutedSurvivalTails.lean) · 임의의 유한 가중분포에서 양측 꼬리와 중복 원자의 항등식, 정확한 검정의 유의수준, 점수 이동, 오차 귀납 단계와 유리 격자 한계, 희귀 변이 반례의 부등식

[비공허성](../lean/BioProblems/Statements/PermutedSurvivalTails.lean) · 세 명 중 한 명이 변이를 지니고 첫 관측만 검열되면 가능한 점수는 0, 1/2, −1/2이다. 열 명 중 한 명이 변이를 지닌 다른 예에서는 정규근사가 5% 기준을 위반한다.

[수치·기호 검증 (SymPy)](../certificates/accurate-computation-survival-statisti-nalpcbi1004071/verify.py) · 1명부터 5명까지 모든 집단 크기와 검열 순서에서 직접 순열과 재귀분포를 대조했다. 0에서의 반례, 비대칭 분포와 오차 예산도 확인했다.

[검증 인증서](../certificates/accurate-computation-survival-statisti-nalpcbi1004071/certificate.json) · [등록 원본과 검증 범위](../problems/accurate-computation-survival-statisti-nalpcbi1004071.json)

## 글리시리진 병용과 작약 성분의 흡수·청소율 · [glycyrrhizin-pharmacokinetics-paeonifl-20920191651876](https://bioproblems.org/api/problems/glycyrrhizin-pharmacokinetics-paeonifl-20920191651876)

[Effects of glycyrrhizin on the pharmacokinetics of paeoniflorin in rats and its potential mechanism](https://pmc.ncbi.nlm.nih.gov/articles/PMC6713085/) · PMC6713085 · Intestinal transport, metabolic stability, Table 1 and Figs. 1–2 · [인용 20회](https://europepmc.org/article/MED/31429612)

**부분 해결** · 표 1의 단위와 집계 방식에 대한 조건부 반례

### 등록 질문과 범위

Paeoniflorin and glycyrrhizin are always used together for the treatment of disease in China clinics; however, the drug-drug interaction between glycyrrhizin and paeoniflorin is still unknown.

원문이 비교한 동물과 세포·미소체의 약동학 차이, 표의 투여량·면적·청소율 일관성과 상호작용 기전의 식별 가능성을 검증한다.

Papp=(ΔQ/Δt)/(AC₀), t½=0.693/k, CLint=V·0.693/t½

### 결론

쥐의 평균 노출은 병용 조건에서 약 28.3% 낮았다. 표 1의 경구 청소율을 통상적인 투여량/노출로 읽으면 두 군 모두 반올림과 개체차를 허용해도 수치가 맞지 않는다.

### 별도 수학 논증과 원문 대조

표 1은 같은 체중당 투여량 D=20 mg/kg=20,000 µg/kg과 각 군 6마리의 평균을 제시한다. 양의 개별 곡선 아래 면적(area under the curve, AUC)을 xᵢ, 평균을 m이라 하자. 경구 겉보기 청소율(apparent oral clearance, CL/F)이 D/xᵢ라면 m²D/xᵢ−D(2m−xᵢ)=D(xᵢ−m)²/xᵢ≥0이다. 평균을 취한 뒤 m으로 나누면 m·평균(CL/F)≥D이다. 모든 xᵢ가 같을 때만 등호가 된다. 단순히 평균의 역수와 역수의 평균을 같다고 둔 계산을 피했다.

AUC의 단위는 µg·h/L, 청소율은 L/h/kg이다. 소수 둘째 자리 반올림을 허용해도 대조군의 곱은 282.025×36.515=10,298.142875 이하이고 병용군은 202.295×49.755=10,065.187725 이하다. 둘 다 20,000 미만이다. 위 정의라면 필요한 평균 하한은 각각 약 70.92와 98.87이다. 어느 열에서 오류가 났는지는 정해지지 않으며 이 하한을 실제 측정값으로 대체하지 않는다. 진정한 전신 청소율을 별도로 측정했다면 이 반례의 전제도 달라진다. 표의 시간 가중 면적(AUMC)은 ∫tC(t)dt이므로 차원에 h가 하나 더 필요하다.

평균 AUC의 비 202.29/282.02는 약 0.7173이다. 선형 모형의 AUC=DF/CL에서 생체이용률 F와 청소율 CL을 같은 양의 비율로 바꿔도 같으며 0<F≤1 안에서도 이런 쌍은 무수히 많다. 흡수만 줄거나 소실만 늘어난 경우도 같은 비를 만들 수 있다. 혈중 곡선의 변화만으로 특정 기전을 분리하지 못한다.

원문의 겉보기 투과도 Papp 식에서 면적을 cm², 농도를 µmol/L, 이동량을 µmol/s로 두면 cm/s를 얻으려면 먼저 농도를 1,000으로 나눠 µmol/cm³로 바꾼다. 방향 간 비에서는 공통 계수가 사라져 2170/802≈2.71과 2520/715≈3.52를 얻는다. 미소체 결과는 환산 인자 V=2,000 µL/mg일 때 각각 53.72와 85.56 µL/min/mg로 기재값과 반올림 수준에서 맞는다. 이는 요약 숫자의 일관성 점검이며 개체별 자료나 사람의 상호작용을 검증한 결과가 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PaeoniflorinExposureAudit.lean) · 임의의 유한 표본에서 겉보기 청소율과 노출 평균의 곱이 투여량 이상임을 증명하고 두 군의 상한과 모순됨을 확인했다. 농도 단위 변환과 공통 배율 불변성도 증명했다.

[비공허성](../lean/BioProblems/Statements/PaeoniflorinExposureAudit.lean) · 양의 노출값 200과 투여량 20,000에서 겉보기 청소율은 100이다. 각 군에서 표에 유리하게 두 평균을 모두 반올림 상한까지 올려도 불일치가 남는다.

[수치·기호 검증 (SymPy)](../certificates/glycyrrhizin-pharmacokinetics-paeonifl-20920191651876/verify.py) · 역수의 쌍별 차이, 반올림 구간, 양방향 수송비와 미소체 반감기에서 환산한 청소율

[검증 인증서](../certificates/glycyrrhizin-pharmacokinetics-paeonifl-20920191651876/certificate.json) · [등록 원본과 검증 범위](../problems/glycyrrhizin-pharmacokinetics-paeonifl-20920191651876.json)

### 문제 분해 (로드맵)

개체별 자료와 청소율 산출 정의를 대조하고, 관측된 약동학 차이 중 흡수와 전신 소실 경로가 각각 차지하는 기여를 판정해야 한다.

## 줄기세포가 재구성한 조직의 국소 탄성과 압입 곡선 · [biological-mechanical-interplay-macro-41598018218606](https://bioproblems.org/api/problems/biological-mechanical-interplay-macro-41598018218606)

[Biological and mechanical interplay at the Macro- and Microscales Modulates the Cell-Niche Fate](https://pmc.ncbi.nlm.nih.gov/articles/PMC5834609/) · PMC5834609 · Atomic force microscopy characterization, Eqs. (1)–(2) and tissue integration results · [인용 14회](https://europepmc.org/article/MED/29500447)

**부분 해결** · 기존 접촉식의 역문제와 관측 한계 검증

### 등록 질문과 범위

Early tissue formation mechanisms, however, remain largely unknown given complex in-vivo multifactoriality, and limited tools to effectively characterize and correlate specific micro-scaled bio-mechanical interplay.

구형 탐침에서 관측 가능한 탄성계수와 기하 조건, 측정오차 및 공배양에 따른 세포와 기질의 기여를 구분한다.

F=E[(a²+R²)log((R+a)/(R−a))/2−aR]/(1−ν²), δ=(a/2)log((R+a)/(R−a))

### 결론

구형 탐침에서 양의 압입 깊이는 접촉 반지름을 유일하게 정한다. 하중 곡선 전체로도 영률과 푸아송비를 동시에 분리할 수 없다. 작은 압입에서만 통상적인 3/2승 법칙이 나온다.

### 별도 수학 논증과 원문 대조

식 (1)과 (2)에서 탐침 반지름 R=2 µm, x=a/R∈[0,1), L=log((1+x)/(1−x))/2라 두면 δ/R=D=xL, F=E*R²B, B=(1+x²)L−x이며 E*=E/(1−ν²)다. R>0, E>0, |ν|<1을 가정한다. D′=L+x/(1−x²)>0이고 B′=2xD′이다. D(0)=B(0)=0이고 x가 1로 갈 때 둘 다 무한대로 간다. 따라서 모든 양의 깊이에 대해 유일한 x가 있고 B>0이다. x=1은 유한한 하중의 해가 아니다.

영률(Young’s modulus) E는 ν를 알면 F(1−ν²)/(R²B)이다. ν를 다른 값 u로 바꾸며 E를 E(1−u²)/(1−ν²)로 바꾸면 모든 깊이의 하중이 같다. 깊이가 0이면 E*도 구할 수 없다. 미분하면 dF/dδ=2aE*이므로 깊이 오차에 대한 하중의 상대 민감도는 2xD/B다. 양의 관측 범위 [F₋,F₊], [δ₋,δ₊]에서 E*의 정확한 최솟값은 F₋/[R²B(x(δ₊))], 최댓값은 F₊/[R²B(x(δ₋))]이다. δ₋가 0에 접근하면 균일한 상한이 사라진다.

D=x²+x⁴/3+O(x⁶), B=4x³/3+8x⁵/15+O(x⁷)이므로 작은 압입의 선도항은 F∼(4/3)E*√R·δ^(3/2)이다. 원문의 유한 접촉 두 식 사이에 부호 모순은 없다. 연구의 원자힘현미경(atomic force microscopy, AFM)은 표면 국소 수직 응답을, 인장 시험은 조직 전체의 길이 방향 응답을 측정한다. 단순 혼합 가정에서조차 하나의 값 λE₁+(1−λ)E₂에는 0<λ<1일 때 E₁을 h만큼, E₂를 −λh/(1−λ)만큼 변동한 동등한 해가 있다. 이 접촉식만으로 공배양의 세포 기여를 특정할 수 없다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/StemMatrixContact.lean) · 압입 깊이의 엄격한 증가, 로그와 하중 괄호의 도함수, 영률 역산, 같은 하중을 만드는 매개변수 변환 및 영점

[비공허성](../lean/BioProblems/Statements/StemMatrixContact.lean) · 지름 4 µm인 원문의 탐침에서 접촉 반지름을 1 µm로 두면 무차원 반지름이 1/2이고 로그가 양수다.

[수치·기호 검증 (SymPy)](../certificates/biological-mechanical-interplay-macro-41598018218606/verify.py) · 두 도함수의 관계, 원점 멱급수와 민감도 계수, 양의 접촉 예

[검증 인증서](../certificates/biological-mechanical-interplay-macro-41598018218606/certificate.json) · [등록 원본과 검증 범위](../problems/biological-mechanical-interplay-macro-41598018218606.json)

### 문제 분해 (로드맵)

세포와 기질이 섞인 표면의 공간별 관측을 벌크 인장 자료와 연결해 공배양에서 각각의 기여를 독립적으로 추정해야 한다.

## 자궁경부암 세포의 분열 주기가 어긋나는 속도 · [impact-variability-cycle-periodicity-nalpcbi1011080](https://bioproblems.org/api/problems/impact-variability-cycle-periodicity-nalpcbi1011080)

[Impact of variability in cell cycle periodicity on cell population dynamics](https://pmc.ncbi.nlm.nih.gov/articles/PMC10313040/) · PMC10313040 · Eqs. (1)–(5), Figs. 2–3, S2–S4 and period variability · [인용 12회](https://europepmc.org/article/MED/37339124)

**부분 해결** · 비동기화 지표 해석의 반례와 제한된 모형의 속도 정리

### 등록 질문과 범위

The rate and factors that control cellular desynchronization remain largely unknown.

세포 주기와 초기 DNA 변동이 두 시점의 카이퍼 거리에 미치는 영향, 시간 척도·분산·관측 간격과 장기 비동기화 속도를 검증한다.

Σ=max(F₁−F₂)+max(F₂−F₁), DNA(t)=DNA₀[1+1/(1+exp(−24(t−2τ/3)))], 식 (5)의 중점 (2τ+ετ)/3

### 결론

두 시점의 분포가 같아도 모든 세포가 동시에 분열할 수 있다. 주기 평균과 분산이 같아도 동기화 회복 시점이 다른 반례를 구했다. 연속적인 고정 주파수 모형에서는 시간에 반비례하는 거리 상한을 증명했다.

### 별도 수학 논증과 원문 대조

카이퍼 거리(Kuiper distance)는 두 누적분포함수 차이의 최댓값과 최솟값 차이다. 일반 분포에는 상한과 하한을 쓴다. 임의 구간의 확률 차이의 절댓값에 대한 상한이므로 0부터 1까지이고, 0은 두 분포가 같다는 뜻이다. 원형 자료의 절단점을 옮기면 양쪽의 차이에서 상수 하나가 빠지고 순서만 순환하므로 범위는 그대로다. 같은 엄격한 증가함수로 자료를 바꿔도 동일하다. 모두 한 위상에 모인 집단을 정확히 한 주기 간격으로 재면 거리 0이다. 반대로 서로 겹치지 않는 넓은 두 구간의 균등분포도 거리 1이다. 그림 2의 양 끝값만 보고 집단 내 동기화를 판정하면 두 경우 모두 오류가 난다.

식 (4)의 지수는 −24(t−2τ/3)이다. 식 (5)는 분자 2τ+ετ를 3으로 나누고 끝점을 τ로 유지한다. 본문처럼 전체 주기를 P=τ+ετ로 바꾸려면 중점은 2P/3, 끝점은 P로 바뀌어야 한다. τ=24, ετ=3이면 17과 18로 다르다. 그림 3A 설명의 가우스 오차함수와 본문의 로지스틱 함수도 동일하지 않다. 식 (4)에서 t를 시간 단위로 읽으면 합성 증가분이 10%에서 90%에 이르는 간격은 2 log(9)/24시간이다. 이 식만으로는 약 8시간의 합성 구간을 정의할 수 없으며 별도의 단계 경계가 필요하다. 정규 오차가 양의 분산이면 음의 주기와 음의 초기량에도 확률을 준다. 아래 정리는 양의 주기를 따로 가정하며 논문 구현이 이를 처리한 방식을 추정하지 않는다.

공통 위상에서 시작한 같은 가중치의 계통이 한 번 뽑은 주기를 계속 유지한다고 하자. 앞의 두 주기 법칙은 평균 2와 분산 1을 공유하지만 첫째는 시간 3에 전부 되돌아오고 둘째는 2와 4의 위상이 돌아오지 않는다. 이는 정규분포만의 비교가 아니라 분산만으로 보편적인 속도를 결정할 수 없음을 보이는 예다.

연속형의 경우 주파수 w=1/P가 양의 유계 구간에서 밀도 g를 갖고 밖에서는 0이며 총변동 V가 유한하다고 하자. 관측 시점의 위상은 tw의 소수 부분이다. 각 길이 1/t의 구간 [j/t,(j+1)/t)에서 위상이 [0,u]일 지시함수에서 u를 빼면 적분이 0이다. g의 상수 부분을 버리면 가중 적분 오차는 해당 구간의 변동량을 t로 나눈 값 이하다. 더하면 균등 위상으로부터 누적분포 오차는 V/t 이하, 두 시점 t,s>0의 거리는 2V(1/t+1/s) 이하이다.

초기 DNA 양 A>0이 고정일 때 식 (4)를 주기별로 적용하면 A<z<2A에서 DNA≤z인 위상의 길이는 u(w,z)=clip[2/3+(w/24)log((z−A)/(2A−z)),0,1]이다. 양 끝 밖은 0 또는 1이다. w에 단조라서 변동량이 1 이하이다. 각 구간에서 g를 상수로 두었을 때도 가변 위상 한계의 최대·최소 차이만큼 오차가 더 생긴다. 따라서 극한 누적분포 ∫g(w)u(w,z)dw에 대한 오차는 (V+sup g)/t 이하이다. 독립인 양의 초기량을 혼합해도 조건부 상한이 그대로다. 고정된 관측 간격에서도 이 상한은 유효하지만 정확한 감소율이나 매 시점의 단조 감소를 뜻하지 않는다. 두 경험분포의 균일 오차가 e₁,e₂이면 거리 오차는 최대 2(e₁+e₂)다. 원문의 그림 S2–S4는 특정 모의실험에서 나타난 경향을 제시한다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumorCycleDesynchrony.lean) · 식 (5)의 중점 차이와 보정, 단일 곡선의 단조성, 절단점 불변성, 거리 오차와 주기 회귀, 동일한 두 모멘트의 반례와 두 시점 상한

[비공허성](../lean/BioProblems/Statements/TumorCycleDesynchrony.lean) · 주기가 1과 3인 동등 혼합과 1·2·4에 가중치 1/3·1/2·1/6을 둔 분포는 두 모멘트가 같지만 시간 3에 전체가 복귀하는 것은 전자뿐이다.

[수치·기호 검증 (SymPy)](../certificates/impact-variability-cycle-periodicity-nalpcbi1011080/verify.py) · 로지스틱 함수의 기울기와 중점, 주기 교체, 두 분포의 확률과 모멘트 및 동시 복귀 조건

[검증 인증서](../certificates/impact-variability-cycle-periodicity-nalpcbi1011080/certificate.json) · [등록 원본과 검증 범위](../problems/impact-variability-cycle-periodicity-nalpcbi1011080.json)

### 문제 분해 (로드맵)

계통별로 주기가 다시 추출되고 분열로 표본 가중치가 바뀌는 원 모형에서 초기 DNA 변이와 주기 잡음을 함께 반영한 속도, 실제 시계열의 표본 오차를 구해야 한다.

## 암 수술용 형광 표지자의 최대 대비 시점 · [prediction-optimal-contrast-times-1jbo2511116005](https://bioproblems.org/api/problems/prediction-optimal-contrast-times-1jbo2511116005)

[Prediction of optimal contrast times post-imaging agent administration to inform personalized fluorescence-guided surgery](https://pmc.ncbi.nlm.nih.gov/articles/PMC7667427/) · PMC7667427 · Eqs. (1)–(10), Table 1 and Fig. 7 · [인용 6회](https://europepmc.org/article/MED/33200596)

**부분 해결** · 실수 정의역 오류의 반례 및 근사식 보정

### 등록 질문과 범위

Fluorescence guidance in cancer surgery (FGS) using molecular-targeted contrast agents is accelerating, yet the influence of individual patients' physiology on the optimal time to perform surgery post-agent-injection is not fully understood.

표지자 한 종류와 두 종류를 쓰는 경우, 혈관 유출과 결합률에 따른 최대 대비 시간의 실수 정의역, 특이 경계, 관측 잡음과 원래 영상 모형의 차이를 검토한다.

k₂a=k₂/(1+BP), Tmax,SA≈log(K₁′/K₁)/(k₂′−k₂a), CVR=abs(μT−μB)/√(σT²+σB²)

### 결론

두 형광 표지자의 대비 시간을 주는 식 (10)은 양의 결합 능력에서 두 실수 로그가 모두 정의되지 않는다. 양의 비에 로그를 한 번 취해 보정하고 결합이 사라지는 경계와 단일 표지자 식의 성립 조건을 구했다.

### 별도 수학 논증과 원문 대조

식 (10)에서 k=k₂>0, b=BP≥0, a=k/(1+b)라 두자. 두 실수 로그의 인수는 U=1/k²−1/a²=−b(2+b)/k²와 V=2/k²−2/(ka)=−2b/k²다. b>0에서는 모두 음수이고 b=0에서는 둘 다 0이다. 실수 로그의 차이 법칙을 원식에 그대로 적용할 수 없다. 양수 −U와 −V에 로그를 쓰거나 처음부터 log(U/V)를 쓰는 보정이 필요하다. Lean에서는 로그를 취하기 전 실수의 양수 정의역 조건을 따로 검사했다.

보정하면 T=10(1+b)log(1+b/2)/(kb)이다. log(1+x)는 x>0에서 x/(1+x)와 x 사이이므로 5/k<T≤5(1+b)/k다. 따라서 오른쪽 극한은 5/k다. b에 대한 미분값에 kb²/10을 곱하면 b(1+b)/(2+b)−log(1+b/2)이고 이는 b²/[2(2+b)] 이상이다. k에 대해서는 역비례한다. b=0에서 동일한 동역학과 입력을 가진 두 표지자는 차이가 항상 0일 수 있다. 극한을 이때의 유일한 최적 시점으로 읽지 않는다. 그림 7의 비교 문단은 계수 10을 비례 편향을 줄이기 위한 경험적 보정으로 명시한다.

식 (9)에서 s=k₂′, r=K₁′, K=K₁을 양수라 할 때 K exp(−at)=r exp(−st)의 유일한 교점은 s≠a이면 log(r/K)/(s−a)다. 두 부호가 같을 때만 양의 시간이고 r=K이면 0이다. s=a이면 r=K일 때 항상 같고 그 외에는 교점이 없다. 이 두 항의 차이가 신호 차이의 도함수인 단순 모형에서는 교점에서 그 도함수의 기울기가 (s−a)K exp(−at)이므로 s<a이면 부호 있는 차이의 최대, s>a이면 최소다. 절댓값과 분산으로 나눈 대비에는 별도 비교가 필요하다.

정확히 식 (8)의 평균 차이를 D, 분산 합을 W>0으로 두면 대비 제곱은 D²/W다. 매끄러운 내부에서 D≠0이면 극값의 필요조건은 2WD′=DW′이다. 유한한 닫힌 시간 범위에서 끝점, 정지점, 영점과 비매끄러운 지점을 비교해야 하며 W=0에서는 원래 지표가 정의되지 않는다. 식 (6)에서 (7)로 넘어갈 때 무시한 항은 (Cf,T−Cf,C)/Cf,C로, 분모가 작을 때에는 작은 절대 차이가 큰 오차를 낼 수 있다. 식 (3)과 (4)를 더하면 결합 교환항은 소거되지만 유출은 자유 농도에만 걸리므로 총량만으로는 일반적으로 닫힌 단일 지수식이 되지 않는다. 그림 7의 상관관계는 일반적인 최댓값 정리가 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/FluorescenceTimingDomain.lean) · 두 인수의 음수 부호와 보정식, 결합 능력 0에 접근하는 양쪽 한계 부등식, 증가율의 부호, 지수항 교점과 대비의 미분 조건

[비공허성](../lean/BioProblems/Statements/FluorescenceTimingDomain.lean) · 종양 유출률 2와 결합 능력 1이면 겉보기 유출률은 1이고 로그의 두 인수는 −3/4와 −1/2다. 둘의 비는 3/2이다.

[수치·기호 검증 (SymPy)](../certificates/prediction-optimal-contrast-times-1jbo2511116005/verify.py) · 두 인수 분해, 반례, 비의 약분, 극한, 도함수와 증가 여유 및 교점 대입

[검증 인증서](../certificates/prediction-optimal-contrast-times-1jbo2511116005/certificate.json) · [등록 원본과 검증 범위](../problems/prediction-optimal-contrast-times-1jbo2511116005.json)

### 문제 분해 (로드맵)

원문의 혈장 입력과 두 조직의 결합·유출 동역학, 시간별 분산을 함께 넣어 환자별 관측 구간에서 실제 최대가 되는 조건을 판정해야 한다.

## 암세포의 상피·간엽 전환과 유전자 조절 방향 · [computational-approach-perturbation-in-41540025005979](https://bioproblems.org/api/problems/computational-approach-perturbation-in-41540025005979)

[A computational approach for perturbation-induced EMT transitions](https://pmc.ncbi.nlm.nih.gov/articles/PMC12615684/) · PMC12615684 · Modeling transcriptional perturbations, Eqs. (1)–(3), 26 nodes and 100 edges · [인용 6회](https://europepmc.org/article/MED/41233338)

**부분 해결** · 인쇄된 갱신 규칙과 분산 해석의 조건부 반례

### 등록 질문과 범위

Despite significant progress from both experimental and computational approaches, the details of how the EMT GRN initiates EMT in response to various external inputs is still not well understood.

외부 한두 신호가 주는 전환 효과를 평가하기 위해 방향성 조절망의 갱신 부호, 불만족 연결 수와 연속식·확률식의 관계를 검토한다.

ΔE=−2sᵢΣⱼJᵢⱼsⱼ, f=Σᵢ<ⱼθ(−sᵢJᵢⱼsⱼ), U(t+h)=U(t)e^(−h/τ)+D√(1−e^(−2h/τ))Z

### 결론

방향성 조절망에서 인쇄된 갱신량이 하나의 에너지 차이가 되려면 자기 연결이 없고 양방향 가중치가 같아야 한다. 활성 연결 하나의 부호 반례와 잡음 분산 보정식을 증명했다.

### 별도 수학 논증과 원문 대조

Methods는 +1을 활성으로 두고 ΔE=−2sᵢΣⱼJᵢⱼsⱼ에 대해 min(1,exp(−ΔE/T))로 갱신한다. 대칭이고 자기 연결이 없을 때 정렬 에너지 E=−Σᵢ<ⱼJᵢⱼsᵢsⱼ의 반전 차이는 +2sᵢΣⱼJᵢⱼsⱼ이다. 단일 양의 연결의 정렬 상태에서는 인쇄식의 반전 확률이 1이고 이 에너지에 맞춘 확률은 exp(−2/T)이다. 인쇄식은 이 대칭 경우에 반대 에너지 −E와는 맞는다. 구현 오류 여부와는 구분한다.

자유롭게 반전 가능한 두 부호 x,y와 다른 노드에서 오는 고정장 h,g를 생각하자. 올바른 정렬 부호를 기준으로 두 순서에 따른 누적 비용 차이는 4xy(Jᵢⱼ−Jⱼᵢ)다. 한 노드를 두 번 뒤집으면 비용 합은 4Jᵢᵢ다. 인쇄 부호에서는 둘 다 부호만 바뀐다. 경로에 무관한 실수 에너지 차이라면 두 값이 0이어야 하므로 대칭성과 대각선 0이 필요하다. 반대로 이 조건에서 위의 쌍합에 고정장 항 −Σhᵢsᵢ를 더하면 충분하다. 고정 노드의 입력은 고정장으로 옮기고 자유 노드 부분행렬에 조건을 적용한다.

식 (1)에서 없는 연결을 세지 않으려면 θ(0)=0을 명시하거나 연결만 합산해야 한다. 방향망에서는 J₂₁=1, J₁₂=0인 두 노드가 반대 부호일 때 상삼각 합이 실제 불만족 연결 하나를 빠뜨린다. 방향성 연결 자체를 세려면 0이 아닌 모든 순서쌍에서 (1−sᵢJᵢⱼsⱼ)/2를 합한다. 대칭이면 한 방향만 세어야 중복이 없다. 이 개수의 변화를 사용하면 들어오는 연결과 나가는 연결이 모두 기여한다.

T>0에서 각 자유 노드를 양의 확률로 뽑으면 모든 단일 반전이 가능해 유한 상태 사슬은 기약이다. 대칭 제안에서 에너지 차이가 존재하면 정·역 전이비가 exp(−ΔE/T)이므로 해당 볼츠만 분포가 불변이다. 수렴에는 비주기성도 필요하고 모든 반전이 수용되는 경우 두 단계 주기가 가능하다. T가 커지면 수용률은 1로, 0에 양의 쪽에서 접근하면 양의 비용만 0으로 간다. 언젠가 도달할 확률과 유한한 고정·완화 시간 뒤 표지 점수가 임계값을 넘을 확률은 다르다.

식 (2)의 단일 조절 인자는 z≥0에 대해 (1+λz)/(1+z)이며 λ>1이면 증가하고 λ<1이면 감소한다. 이는 이진 반전 확률과 동일한 식이 아니다. 식 (3)에서 a=exp(−h/τ), h,τ>0이고 독립인 표준정규 혁신을 쓰면 w′=a²w+D²(1−a²)다. 유일한 불변 분산은 D²이다. 본문처럼 D 자체를 분산으로 해석하려면 계수를 √D로 바꿔야 한다. D=0.04의 경우 인쇄식의 불변 분산은 0.0016이다. 유한하게 잡음을 가할 때에는 wₙ=D²+a^(2n)(w₀−D²)이고 잡음을 제거한 별도 단계에는 이 불변분산 결론을 적용하지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/EmtSignedUpdates.lean) · 에너지 변화 부호, 두 갱신 순서의 차이와 대칭성 필요충분조건, 자기 연결 왕복, 방향성 연결 누락과 합산 보정, 잡음의 불변 분산 및 목표 분산 보정

[비공허성](../lean/BioProblems/Statements/EmtSignedUpdates.lean) · 양의 연결로 이어진 두 상태가 모두 +1인 예에서 한 상태를 바꾸면 불만족 연결은 0에서 1로 는다. 인쇄된 변화량은 −2이고 정렬 에너지의 실제 변화량은 +2다.

[수치·기호 검증 (SymPy)](../certificates/computational-approach-perturbation-in-41540025005979/verify.py) · 두 경로의 차이, 자기항 불변성, 분산·상관시간과 이동 힐 함수의 도함수

[검증 인증서](../certificates/computational-approach-perturbation-in-41540025005979/certificate.json) · [등록 원본과 검증 범위](../problems/computational-approach-perturbation-in-41540025005979.json)

### 문제 분해 (로드맵)

논문의 방향성 26개 노드와 100개 연결에서 사용한 실제 구현을 확인하고 한 개와 두 개 신호의 전환 확률과 연속 모형의 분류 결과를 대조해야 한다.
