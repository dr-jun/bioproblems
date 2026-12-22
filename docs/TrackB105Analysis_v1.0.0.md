# Track B 제105차 수학 검증

기존 질문과 수학적 범위를 보존했다. 상태는 원문 모형에 대한 판정이다. 임상 효과나 치료 권고로 확대할 수 없다. 기존 결과의 독립 재검증과 추가 분석이며 저자가 남긴 추측의 최초 풀이로 집계하지 않는다.

## 대장암에서 대식세포 두 유형의 대사 차이 · [genome-scale-modeling-predicts-isci2023107569](https://bioproblems.org/api/problems/genome-scale-modeling-predicts-isci2023107569)

**부분 해결** · [PMC10474475](https://pmc.ncbi.nlm.nih.gov/articles/PMC10474475/) · NIH iCite 11회 · INIT reaction weights, Fig. 4, enzyme knockout distance

대식세포 M1과 M2의 대사 흐름 차이, 결손 후 차이가 줄어드는 조건과 실제 세포에서의 대사 차이를 구분한다. 영벡터와 분모가 0인 경우를 포함한다.

W=5 log(E/E₇₅) | G=1−d(M1WT,M2KO)/d(M1WT,M2WT)

**판정**  결손 후 두 대사 상태의 차이가 줄어드는 정확한 조건을 구했다. 같은 세 벡터도 각도와 크기 중 무엇을 비교하는지에 따라 결론이 뒤집힌다.

### 별도 수학 논증

발현량과 절단값이 양수이면 INIT 가중치는 비율이 1일 때 0이며 단위 변경에 불변이다. 발현량 0은 별도 처리해야 한다. 이 가중치만으로 모형에서 가능한 여러 흐름의 확률은 정해지지 않는다.

M1, M2, 결손 후 M2를 A,B,C라 쓰면 본문이 지시한 코사인 거리에서 x=cos(A,B), y=cos(A,C)다. 세 벡터가 0이 아니고 x<1일 때 G=(y−x)/(1−x)로, y>x인 경우에만 양수다. 범위는 1−2/(1−x)부터 1이다. x가 1이면 정규화가 불가능하다. 백분율은 100G다. 각 코사인 오차가 ε 이하면 y−x가 2ε보다 클 때에만 그 오차 상자 전체에서 엄격한 개선을 보장할 수 있다. 단, x=1 경계는 제외한다.

표시식에 유클리드 거리를 그대로 쓰면 제곱거리는 길이 차의 제곱과 두 길이 곱에 코사인 거리의 두 배를 곱한 값의 합이다. A=(1,0), B=(0,1), C=(3,0)이면 코사인 점수는 1이지만 길이를 포함하면 1−√2다. 이 차이는 원문 그림 5의 순위가 다른 거리 정의로 자동 이전되지 않는다는 뜻이다. 투영 좌표의 각도는 원래 대사 좌표의 각도라는 보장도 없다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/MacrophageFluxDistance.lean) · 각도 점수의 부호·범위, 길이와 각도의 분해, 음의 점수 반례
- [수치·기호 검증 (SymPy)](../certificates/genome-scale-modeling-predicts-isci2023107569/verify.py) · 발현량 배율, 거리별 반대 판정, 영점과 극단 점수
- 원문 대조 · 방법은 코사인 거리를 명시하지만 수식에는 벡터 차의 노름을 썼다. 두 해석을 분리했다. 결과 본문의 기준 M2와 마지막 식에서 거리를 재는 기준 M1도 구분해야 한다.
- 문제 분해 (로드맵) · 실제 대사 흐름의 공통 좌표, 검증 표본에서의 차이 및 각 반응의 기여도를 확정해야 한다.
- [등록 질문](../problems/genome-scale-modeling-predicts-isci2023107569.json) · [가정과 증인](../lean/BioProblems/Statements/MacrophageFluxDistance.lean) · [인증서](../certificates/genome-scale-modeling-predicts-isci2023107569/certificate.json)
- 원문 SHA-256 `49d4729ddbaac2d4f6d6e44724f47108d442297117de7a396a299417e4072433`

## 암세포 침윤 돌기의 반복 빈도와 이동 속도 · [computational-modeling-invadopodia-pro-41598022052249](https://bioproblems.org/api/problems/computational-modeling-invadopodia-pro-41598022052249)

**부분 해결** · [PMC8786978](https://pmc.ncbi.nlm.nih.gov/articles/PMC8786978/) · Europe PMC 8회 · Eqs. (29)–(33), Figs. 4 and 7

기질에서 돌출·수축·절단 주기의 빈도와 돌기 끝 속도의 관계를 분석한다. 그림 4의 세 지속시간, 순변위와 이동거리, 주기마다 기질이 달라지는 경우도 고려한다.

Cẋ=F | f=1/(p+60+20) | V=(pu+60v+20w)/(p+80)

**판정**  그림 4의 주기는 140·200·320초다. 이동 속도와 주파수가 반대로 변할 필요충분조건을 구하고, 매 주기 이동거리가 달라지는 경우까지 분리했다.

### 별도 수학 논증

원문 식 (29)–(33)의 힘과 저항이 정하는 끝점 궤적에서 각 구간 속도를 적분하고 구간 시간으로 나눈 값을 u,v,w라 둔다. 축 성분을 쓰면 부호가 있는 전진율이고, 속력의 평균을 쓰면 같은 식이 경로 길이에 적용된다. 돌출이 p초, 수축과 절단이 각각 60, 20초일 때 V=u+(60v+20w−80u)f다. 60·120·240초의 세 실험에서 돌출 시간 비중은 각각 3/7, 3/5, 3/4다.

단계 평균이 고정돼 있다면 4u>3v+w일 때만 낮은 빈도에서 빨라진다. 등호면 같고 반대면 느려진다. 일반적으로 p<q일 때 두 주기 이동량 X,Y에 대해 Y(p+80)>X(q+80)가 정확한 증가 조건이다. 여러 주기는 총 이동량을 총 시간으로 나눈다. 어떤 같은 빈도에도 다른 속도를 주는 구간 평균은 존재하지만 이 예가 전체 힘 방정식의 해라는 주장은 하지 않는다. 그림 7의 경계 통과처럼 거리 자체가 달라지면 일정 평균 가정은 별도로 확인해야 한다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ProtrusionCycleSpeed.lean) · 세 빈도, 시간평균과 주파수의 관계, 단조 조건과 동일 빈도 반례
- [수치·기호 검증 (SymPy)](../certificates/computational-modeling-invadopodia-pro-41598022052249/verify.py) · 단계별 시간 비율, 두 주기의 가중 평균, 순변위와 경로 길이
- 원문 대조 · 그림 4c의 설명과 본문에는 돌기 끝과 핵의 속도가 혼재한다. 4e에서 회귀한 거리를 순간 속도로 바꾸지 않았다.
- 문제 분해 (로드맵) · 기질 변화와 결합된 전체 역학에서 각 단계의 평균 속도가 지속시간에 따라 어떻게 달라지는지 규명해야 한다.
- [등록 질문](../problems/computational-modeling-invadopodia-pro-41598022052249.json) · [가정과 증인](../lean/BioProblems/Statements/ProtrusionCycleSpeed.lean) · [인증서](../certificates/computational-modeling-invadopodia-pro-41598022052249/certificate.json)
- 원문 SHA-256 `704f329dcd9c6f52e75c6739b3429a7d353c9c6ac9ed2d3008322b5b2f565059`

## 전립선암 안드로겐 수용체의 핵 이동 · [intracellular-kinetics-androgen-recept-01038srep22435](https://bioproblems.org/api/problems/intracellular-kinetics-androgen-recept-01038srep22435)

**부분 해결** · [PMC4776155](https://pmc.ncbi.nlm.nih.gov/articles/PMC4776155/) · Europe PMC 8회 · mICS Eqs. (2)–(9)

리간드에 반응한 수용체의 핵 이동 기전과 영상에서 확산·방향성 성분을 구별할 수 있는 조건을 분석한다. 방향이 없는 경우와 겹치는 성분을 포함한다.

G∝exp(−h/(w+Dt))/[(1+4Dt/w)√(1+4Dt/z)] | C=aU+bV+ε

**판정**  확산계수가 커져도 영상 상관이 증가할 수 있는 경계를 구했다. 등방·방향성 신호를 분리할 수 있는 경우와 완전히 겹치는 경우의 해를 밝혔다.

### 별도 수학 논증

식 (3)의 배경을 뺀 상관식에서 w,z는 두 광학 폭의 제곱, h는 공간 지수 분자의 절반, t는 픽셀·주사선 지연의 합이다. w,z>0, D,t≥0에서 D에 대한 로그 미분은 t[h/(w+Dt)²−4/(w+4Dt)−2/(z+4Dt)]다. t=0이면 정보가 없고 t>0이면 대괄호의 영점이 정확한 경계다. w=z=t=D=1에서 h=1과 8은 부호가 반대다. 이는 서로 다른 공간 지연에서의 비교 예다.

식 (7)–(9)에서 배경을 알고 중심을 공유하며 모양이 주어지면 중심값 m=a+b, 다른 위치 값 n=au+bv를 얻는다. u≠v이면 a=(n−vm)/(u−v), b=(um−n)/(u−v)다. 두 값의 오차가 각각 ε 이하면 a의 오차는 (1+|v|)ε/|u−v| 이하다. 모든 위치가 같은 프로필이면 합만 결정된다. 타원 폭이 같으면 회전각도 사라진다. 중심이 다르면 두 위치의 프로필 행렬식이 0이 아닌 조건으로 대체한다. 원문의 모의 수송에서 핵 방향으로의 이동과 양방향 확산을 가르는 데 이런 공간 분해만으로는 부족하다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/AndrogenReceptorSpectra.lean) · 두 성분 진폭의 역산과 중복, 회전 불변성, 확산 민감도 부호 전환
- [수치·기호 검증 (SymPy)](../certificates/intracellular-kinetics-androgen-recept-01038srep22435/verify.py) · 로그 미분, 양·음 기울기, 두 성분 행렬식과 각도 소실
- 원문 대조 · 식 (3)의 공간항과 확산항에 Dt의 계수가 다르므로 각각 유지했다. 표시에 쓰는 진폭 문턱은 식별성 증명이 아니다.
- 문제 분해 (로드맵) · 핵 투과성과 능동 수송, 결합 상태를 시간별 관측에서 분리하고 실제 이동 기전을 검증해야 한다.
- [등록 질문](../problems/intracellular-kinetics-androgen-recept-01038srep22435.json) · [가정과 증인](../lean/BioProblems/Statements/AndrogenReceptorSpectra.lean) · [인증서](../certificates/intracellular-kinetics-androgen-recept-01038srep22435/certificate.json)
- 원문 SHA-256 `7c4f3cff2691f1cdc7d4415c6683db138220f7a242e7377fd27817f9014752bc`

## 다발골수종과 주변 세포의 대사 경쟁 · [mathematical-reconstruction-metabolic-nalpcbi1011374](https://bioproblems.org/api/problems/mathematical-reconstruction-metabolic-nalpcbi1011374)

**부분 해결** · [PMC10503963](https://pmc.ncbi.nlm.nih.gov/articles/PMC10503963/) · Europe PMC 3회 · Eq. (1), S1 Text, MOFA utopia, nadir and NNC

골수종과 기질세포의 공동 대사 모형에서 목적이 둘 이상일 때 대사량의 정규화, 파레토 경계와 실제 공동 배양에서의 대사 교환을 검토한다.

Uᵢ=Fᵢ(xⁱ*) | Nᵢ=inf{Fᵢ(x) : x Pareto efficient} | Lᵢ=(Fᵢ−Uᵢ)/(Nᵢ−Uᵢ)

**판정**  보충자료의 최대화 규약대로라면 정규화 분모가 모든 목적에서 0이 된다. 올바른 경계식을 증명하고 세 목적에서 개별 최적점만으로 최악값을 구할 수 없는 예를 만들었다.

### 별도 수학 논증

목적마다 최대화한 해가 존재하면 그중 i번째 해가 이미 Uᵢ를 달성한다. 따라서 보충식의 maxⱼFᵢ(xʲ*)는 Uᵢ다. 예컨대 (x,1−x), 0≤x≤1에서 양쪽 모두 분모가 0이다. 반대로 처음부터 비용 최소화로 바꾸면 이상점은 최솟값이며 이 경우에만 최악값 쪽에 최대화 기호를 쓸 수 있다.

최대화에서는 비지배해 집합의 하한 Nᵢ를 쓰면 유한한 Nᵢ<Uᵢ에 대해 손실 Lᵢ가 [0,1]에 있고 목적값이 클수록 작다. Nᵢ=Uᵢ이면 경계 위에서 상수인 좌표여서 정규화 전에 분리한다. 목적이 둘이고 각 최대점에서 동률을 다른 목적 최대화로 푼다면 상대 목적 최대점보다 첫째 목적이 낮은 해는 그 점에 지배된다. 따라서 두 끝점으로 실제 하한을 얻는다.

세 목적에서는 (3,0,0),(1,3,0),(1,0,3),(0,2,2)의 볼록껍질을 보자. 세 개별 최대점의 첫째 좌표 최솟값은 1이지만 마지막 점이 양의 가중치 (1,2,2)에서 8로 유일한 최대다. 그러므로 비지배해이며 첫째 좌표의 실제 하한은 0이다. 단순히 max를 min으로 바꾸는 것만으로는 충분하지 않다. 본문 식 (1)의 시간당 성장률 환산은 이 문제와 독립이다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/MyelomaParetoRange.lean) · 출판된 최대화 식의 분모 소실, 두 목적 반례, 보정 점수의 범위와 순서, 세 목적 예의 지지 부등식
- [수치·기호 검증 (SymPy)](../certificates/mathematical-reconstruction-metabolic-nalpcbi1011374/verify.py) · 두 목적의 두 분모, 양의 아핀 변환, 세 목적 예의 최적점과 지지값, 성장률 단위
- 원문 대조 · S1 Text는 처음에 최대화, 뒤에서 최소화를 혼용한다. 최대화 표기에 대한 반례이며 실제 소프트웨어가 같은 식을 실행했다는 뜻은 아니다.
- 문제 분해 (로드맵) · 골수종과 기질세포의 전체 공동 대사망에서 자료에 맞는 경계와 교환량을 검증해야 한다.
- [등록 질문](../problems/mathematical-reconstruction-metabolic-nalpcbi1011374.json) · [가정과 증인](../lean/BioProblems/Statements/MyelomaParetoRange.lean) · [인증서](../certificates/mathematical-reconstruction-metabolic-nalpcbi1011374/certificate.json)
- 원문 SHA-256 `9595c13c6fd555b3554d09937896c4c5e4af87dc860177fda284a042c1989556`

## 에독사반 체내 제거 속도와 유전적 차이 · [population-pharmacokinetics-pharmacoge-40780025004532](https://bioproblems.org/api/problems/population-pharmacokinetics-pharmacoge-40780025004532)

**부분 해결** · [PMC12131839](https://pmc.ncbi.nlm.nih.gov/articles/PMC12131839/) · Europe PMC 3회 · Eqs. (1)–(10), Tables 1 and 2

심방세동 성인 131명의 신장 기능 범위 20.0–135.5에서 유전형 항, 개인차와 신장 기능 효과를 분리할 수 있는 조건 및 자료가 지지하는 범위를 확인한다.

CL/F=28.2(CLcr/61.8)^0.692 | P=θ₄θ₆ᴬ | log(CL/F)=b+e x+t A+r

**판정**  신장 기능에 대한 제거율의 탄력도는 0.692다. 유전형 효과가 신장 기능과 뒤섞이는 경우와 분리 가능한 관측 조건을 구했다.

### 별도 수학 논증

식 (9)의 양수 배율이 식 (10)의 전체 전형값에 작용하는 경우를 따로 검토한다. x=log(CLcr/61.8), t=log θ₆, A는 유전형 지시자, r은 로그 개인차다. 유전형이 비신장 항에만 적용되는 경우에는 합을 먼저 계산해야 하며 이 로그 선형식을 그대로 적용하지 않는다.

고정효과의 차이가 모두 사라지는지 보려면 (x,A)=(0,0),(k,0),(y,1), k≠0에서 두 모형을 빼면 된다. 절편·기울기·유전형 계수가 순서대로 0이다. 반대로 A가 x의 일차식이면 계수 상쇄가 가능하다. 개인차까지 무제약이면 t에 z를 더하고 r에서 zA를 빼도 변하지 않는다. 실제 혼합모형은 개인차에 분포 제약을 주므로 이것만으로 통계적 비식별을 주장할 수 없다.

식 (10)의 1차 미분은 양수, 2차 미분은 음수다. 대표값의 비신장 항과 주항 비율은 1/2820이다. 표 1에서는 환자 수와 측정 수가 각각 131이다. 연구의 비유의성 결과를 유전형 동등성의 증명으로 해석하지 않았다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/EdoxabanClearanceDesign.lean) · 유전형 항과 개인 효과의 교환, 독립 설계의 유일성, 공선성 반례 및 생략된 항의 크기
- [수치·기호 검증 (SymPy)](../certificates/population-pharmacokinetics-pharmacoge-40780025004532/verify.py) · 신장 기능 양 끝값, 탄력도와 곡률, 설계 행렬식, 개인차 상쇄
- 원문 대조 · 최종식 (10)은 비신장 항 0.01 L/h를 무시했다. 표 2와 일치하는 근사다. 선택된 식에서 유전형 항이 사라진 것과 효과가 정확히 0인 것은 구분한다.
- 문제 분해 (로드맵) · 개인차 분포와 표본에 근거한 유전형별 효과 및 신뢰구간을 확정해야 한다.
- [등록 질문](../problems/population-pharmacokinetics-pharmacoge-40780025004532.json) · [가정과 증인](../lean/BioProblems/Statements/EdoxabanClearanceDesign.lean) · [인증서](../certificates/population-pharmacokinetics-pharmacoge-40780025004532/certificate.json)
- 원문 SHA-256 `bd1f3fdae342f324dad544facedf87927faafd7ab8df4feac037258d6fa9ae31`

## 혈류를 모사한 통로에서 암세포의 모양 변화 · [transient-flow-induced-deformation-10237024019209](https://bioproblems.org/api/problems/transient-flow-induced-deformation-10237024019209)

**부분 해결** · [PMC12055957](https://pmc.ncbi.nlm.nih.gov/articles/PMC12055957/) · Europe PMC 1회 · Eqs. (8)–(13), constriction and cross-slot

통로 두 가지와 암세포 두 종류에서 무차원 모수와 모양 적합 기준을 검토한다. 서로 다른 세포와 유동 기하로의 일반화 가능성까지 포함한다.

Ca=μ₀U/Gₛ, η=μₛ/(μ₀a), λ=μc/μ₀ | D=(a₃−a₁)/(a₃+a₁) | h(R,S)=meanᵣ minₛ d(r,s)

**판정**  모양을 결정하는 무차원 비율을 보존하는 변환과, 무게중심이 같은 서로 다른 윤곽도 단방향 오차가 0이 되는 반례를 구했다.

### 별도 수학 논증

외액·내액 점도, 막 점도, 막 전단계수를 같은 양수로 배율 변경하면 식 (8)–(10)이 같다. 따라서 이 비율만 관찰하고 외액 점도를 모르면 절대 척도는 결정되지 않는다. 굽힘 등 다른 무차원수를 고정하지 않은 전체 해가 같다는 주장은 아니다. 양의 축 길이에서는 a₃/a₁=(1+D)/(1−D)다.

식 (13)에 R={(−1,0),(1,0)}, S=R∪{(0,1),(0,−1)}을 넣으면 두 중심은 원점이고 h(R,S)=0이지만 h(S,R)=√2/2다. 임의의 유한 비공집합에서 비음수 항의 평균이 0일 필요충분조건은 각 점이 상대 집합에 속하는 것이다. 그러므로 양방향 최댓값을 쓰면 0일 때 정확히 같은 점 집합이다. 이 수정은 다른 채집 밀도의 영향이나 파라미터 유일성까지 보장하지 않는다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumorProfileMatching.lean) · 축 길이 비의 복원, 무차원 비율 불변성, 진부분집합의 불일치와 양방향 최댓값의 영점
- [수치·기호 검증 (SymPy)](../certificates/transient-flow-induced-deformation-10237024019209/verify.py) · 변형 지표의 길이 배율, 무게중심 일치와 두 방향 거리의 정확한 차이
- 원문 대조 · 식 (13)은 단방향 평균이다. 이를 대칭 거리로 해석하면 반례가 있다. 원문이 단방향 비용으로 사용한 것 자체는 오식이 아니다.
- 문제 분해 (로드맵) · 형태와 시간 정보를 함께 써 두 세포주·두 통로에서 추정한 물성의 전달 가능성을 검증하고 다른 세포와 유동으로 일반화해야 한다.
- [등록 질문](../problems/transient-flow-induced-deformation-10237024019209.json) · [가정과 증인](../lean/BioProblems/Statements/TumorProfileMatching.lean) · [인증서](../certificates/transient-flow-induced-deformation-10237024019209/certificate.json)
- 원문 SHA-256 `6e545c6a65746e3c4bef351eff177c3a52ce9b9ba01d8f563fa6b860be6d8464`
