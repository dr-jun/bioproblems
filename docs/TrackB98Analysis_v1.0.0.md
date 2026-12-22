# Track B 제98차 수학 검증

기존 질문과 수학적 범위를 보존했다. 상태는 원문 모형에 대한 판정이다. 임상 효과나 치료 권고로 확대할 수 없다. 기존 결과의 독립 재검증과 추가 분석이며 저자가 남긴 추측의 최초 풀이로 집계하지 않는다.

## 종양세포의 접촉 억제와 다섯 성장 법칙 · [universal-principles-cell-population-growth-210810000](https://bioproblems.org/api/problems/universal-principles-cell-population-growth-210810000)

**완전 증명** · [2108.10000](https://arxiv.org/abs/2108.10000) · OpenAlex 7회 · Results, Analytical framework to Well-mixed population growth, Summary of theoretical predictions

유한 격자 1≤n≤l, 비음수 증식·사멸률, 차원 d≥1, 0≤ω≤l−1. 동일한 국소 분열 규칙에서 지수·방사형·프랙탈·일반화 로지스틱·곰페르츠 성장식이 나오는지 각각의 가정과 오차, 공집단과 포화 경계를 포함해 판정한다. 본문 평균장 근사와 유한 무작위 과정의 차이 및 표의 계수도 확인한다.

n′=λn(1−q)−δn, u=n/ℓ | q=C(n−1,ω)/C(ℓ−1,ω) | nₛ=a n^(D/d)

**판정**  다섯 법칙이 같은 분열 규칙에서 성립하는 조건과 근사 오차를 도출했다. 프랙탈 성장의 차단 확률과 표의 방사형 계수는 보정해야 한다.

### 별도 수학 논증

한 칸에 한 세포만 들어가는 ℓ칸 격자에서 현재 배치가 주어졌을 때, 빈 이웃이 있는 세포 수를 S라 하자. 짧은 시간 h에 분열은 λSh, 사멸은 δnh에 각각 o(h)를 더한 기댓값을 갖는다. 이동은 개체수를 바꾸지 않는다. 따라서 생성자의 조건부 순간 변화율은 λE[S|n]−δn이다. n>0에서 q=1−E[S|n]/n로 두면 공통식이 된다. n=0은 흡수 상태이고 n=ℓ에서는 분열이 멎는다. λ=0이면 차단율을 역산할 수 없지만 사멸식은 유지된다. 평균장에서는 이 조건부 변화율을 연속 상태의 벡터장으로 쓴다. 비선형 속도를 무조건부 기댓값에 대입하는 등식은 일반적으로 성립하지 않는다.

1. 모든 다른 칸을 이웃으로 삼으면 ω=ℓ−1이다. n<ℓ이면 q=0이라 지수 성장 또는 감소이며, λ=δ이면 정지한다. 포화 시 q=1이다. ℓ=1이거나 이웃이 전혀 없는 세포는 항상 차단된다. 거의 모든 칸이라는 말만으로 정확한 지수식이 따라오지는 않는다.
2. 반지름 R, 껍질 두께 r에서 상대 두께 x=min(1,r/R)라 하면 분열 가능한 몫은 1−(1−x)^d이다. 부피 단위를 논문처럼 잡아 x=n^(−1/d)라 두면 주항이 d n^(−1/d)이다. 정수 d≥2에서 이차 도함수 절댓값은 d(d−1) 이하이므로 주항의 초과량은 0과 d(d−1)x²/2 사이이다. d=1은 정확하다. n=1에서 주항 대신 원래 껍질 식을 써야 한다. 따라서 방사형 증식 항은 λd n^((d−1)/d)에 크기 λd(d−1)n^(1−2/d)/2 이하인 오차를 갖는다.
3. 표면이 R^D, 부피가 R^d에 비례하면 E[S|n]=a n^(D/d)이고 유효 범위는 0≤a n^(D/d)≤n이다. 따라서 q=1−a n^(D/d−1)이다. 근사적 표면 스케일링일 때 표면 오차 ε가 드리프트에 더하는 양은 λε이다. D=d이면 일정 비율, D=d−1이고 a=d이면 방사형 주항이 된다. d=2, D=3/2, a=1, n=256이면 표면 64개인데 원문 차단식은 32개를 준다. 방사형 표는 1개, 정확한 두께식은 31개이다. 밀도식에서는 n=ℓu이므로 계수에 ℓ^(D/d−1)가 곱해진다. 이 계수를 흡수하지 않는 한 표의 개체수와 밀도를 바꿔 쓸 수 없다.
4. 균일하게 섞인 경우, 기준 세포 외 ℓ−1칸 중 n−1칸이 차 있다. 지정된 이웃 w칸이 모두 차 있을 확률은 C(n−1,w)/C(ℓ−1,w)이다. w>n−1이면 0, w=0이면 1이다. 복원추출한 w개 칸에 기준 칸 포함 또는 중복이 없다는 조건을 달면 정확한 비복원 추출이 된다. 합집합 상계로 차단율과 u^w의 차이는 0 이상 min(1,w(w+1)/(2ℓ)) 이하이다. 지수 W가 무작위이면 이 상계를 평균한다. μ=EW, σ²=Var W, t=−ln u라 하자. 0<u≤1에서 테일러 정리로 0≤E exp(−tW)−exp(−tμ)≤σ²t²/2이다. 따라서 일반화 로지스틱 λu(1−u^μ)−δu의 절대오차는 두 상계의 합에 λu를 곱한 값 이하이다. 고정 w의 큰 격자 극한에는 두 오차가 사라진다.
5. x≥0일 때 0≤x−1+exp(−x)≤x²/2를 x=tW에 적용하면 곰페르츠 증식 항 λuμt의 추가 오차는 λu(μ²+σ²)t²/2 이하이다. 유한 격자 오차는 앞 단계와 동일하게 따로 더한다. μt>0이면 일차항 대비 오차 기준이 논문과 일치한다. μ=0이면 W=0이 거의 확실해 분열하지 않으며, u=1에서는 두 증식 항 모두 0이다. u↓0에서는 u ln u→0이지만 상대 근사는 보장되지 않는다. 정수 W에서는 EW²≥μ라서 평균 이웃 수만 줄여서는 충분하지 않다.

이로써 단일 기작에서 다섯 법칙이 각기 어떤 기하·혼합 가정하에 성립하는지와 서로 같지 않은 범위를 얻는다. 자료에 대한 적합도 순위는 이론의 등식이 아니다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ContactGrowthFiveLimits.lean) · 활성 표면 수와 차단율의 필요충분조건, 두 오식의 반례, 2·3차원 껍질 오차, 양 끝의 속도, 지수함수 일차 근사 오차
- [수치·기호 검증 (SymPy)](../certificates/universal-principles-cell-population-growth-210810000/verify.py) · 프랙탈 밀도 환산과 미분계수, 격자 크기 1~18의 모든 허용 점유수·이웃 수에 대한 초기하 확률 검산
- 원문 대조 · 프리프린트의 fractal_theory 식과 요약표에서 프랙탈 항에 방사형 근사가 반복된다. 방사형 표의 1−1/n도 일반 차원에서 맞지 않는다. 출판본의 수정 여부는 별도이다.
- 문제 분해 (로드맵) · 명시한 원 모형의 수학 질문에 남은 필수 분기 없음.
- [등록 질문](../problems/universal-principles-cell-population-growth-210810000.json) · [가정과 증인](../lean/BioProblems/Statements/ContactGrowthFiveLimits.lean) · [인증서](../certificates/universal-principles-cell-population-growth-210810000/certificate.json)
- 원문 SHA-256 `67c5c2ffceb7e175ec44445c87e3adcb3edbc9bcd8f0d28504371fb1cdfea627`

## 배반포 세포 운명 비율과 공간 정보량 · [information-theoretical-measures-developmental-250523659](https://bioproblems.org/api/problems/information-theoretical-measures-developmental-250523659)

**완전 증명** · [2505.23659](https://arxiv.org/abs/2505.23659) · OpenAlex 1회 · Definitions of PAT, SCF, REP and utility, pseudo-inverse M, Counting Space Cardinality, six ideal propositions, W_REP

세포 n≥1, 운명 z개(본문 z=3), 모든 유한 분포와 빈 종류, 계수에서 배열로의 균일 복원 가정과 그 한계, 이상적인 고정 비율의 여섯 정보량 및 일반 분포의 식별 범위를 판정한다.

M(k)=n!/∏kⱼ! | n S_REP=H(K)+E H(X|K=k) | U=S_PAT−S_REP

**판정**  운명별 세포 수만 주어졌을 때 배열 엔트로피의 정확한 상한과 하한을 증명했다. 균일 배치 가정에서 원 논문의 여섯 이상적 정보량이 모두 복원된다.

### 별도 수학 논증

n≥1개 위치의 운명을 X=(X₁,…,Xₙ), 각 종류의 개수를 K, 그 분포를 pₖ라 하자. z≥1이면 전체 배열 수는 zⁿ이다. 합이 n인 비음수 정수 z개를 나열하는 방법은 n개 표시 사이에 구분자 z−1개를 두는 방법이므로 C(n+z−1,z−1)개다. z=3에서 (n+1)(n+2)/2이다. 고정 개수 k를 갖는 배열은 종류별 위치를 차례로 택하면 M(k)개이다. 각 원상은 공집합이 아니며 서로소라서 원상 집합으로의 사상은 단사이다.

모든 로그를 2진으로 쓰고 0 log 0=0으로 둔다. 배열 x의 확률을 pₖrₖ(x)로 분해한다. pₖ=0인 원상은 합에서 제외해도 된다. 곱의 로그를 전개하면 H(X)=H(K)+ΣpₖH(rₖ)이다. 각 원상에서 H(rₖ)≥0이고 한 배열에 집중할 때에만 0이다. 자연로그로 −q ln q≤−q ln u+u−q에 u=1/M을 대입해 합치고 ln 2로 나누면 H(rₖ)≤log₂M이다. 등호는 원상에서 모두 균일할 때에만 성립한다. 양 끝은 모든 원상에서 동시에 달성되며, 각 점질량에서 균일분포까지 연속 혼합하면 중간값도 전부 달성된다. 따라서 W_REP=H(K)/n이고 S_REP의 정확한 구간은 [W_REP, W_REP+E log₂M(K)/n]이다. 개수만으로 유일할 필요충분조건은 양의 질량을 가진 모든 원상 크기가 1인 것이다.

위치 i의 주변분포를 qᵢ, 그 평균을 p=EK/n라 하면 PAT=H(p), SCF=ΣH(qᵢ)/n, PI=PAT−SCF, CI=SCF−REP, U=PI+CI이다. PI는 위치와 운명의 상호정보량, n CI는 결합분포와 주변분포 곱의 상대 엔트로피이다. 두 양은 로그 부등식으로 음수가 아니다. 균일 복원이면 각 위치에서 종류 j의 조건부 확률이 kⱼ/n이므로 SCF=PAT, PI=0이다. 따라서 이 경우 U=CI=H(p)−[H(K)+E log₂M]/n이다. 일반 배치의 U 구간은 H(p)에서 앞의 REP 구간을 빼면 된다. 개수가 (1,1,0)으로 고정될 때 한 배열만 쓰면 REP=0이고 두 순열을 반반 쓰면 REP=1/2이다.

이상적 고정 k와 균일 복원에서는 PAT=SCF=log₂n−Σkⱼ log₂kⱼ/n, PI=0, REP=(log₂n!−Σlog₂kⱼ!)/n, CI=U=PAT−REP이다. 0!=1이므로 빈 종류도 포함된다. n=1 또는 z=1인 고정 개수에서 여섯 값은 모두 0이다. n=0은 세포당 정규화의 정의역 밖이다. 따라서 원문에서 정의한 확률 모형의 정보량과 균일성 없이도 식별할 수 있는 범위가 결정된다. 개별 모의배아의 표본분포를 참 분포라고 가정하지 않았다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/BlastocystFateEntropy.lean) · 삼각수 계수, 균일 복원의 엔트로피 합과 각 항의 최대화 부등식, 동일한 세포 수에 서로 다른 엔트로피가 가능한 반례
- [수치·기호 검증 (SymPy)](../certificates/information-theoretical-measures-developmental-250523659/verify.py) · 빈 종류의 극한과 1~8세포, 세 운명의 모든 배열 및 다항계수, 조건부 확률의 정규화
- 원문 대조 · SCF의 P(Z,N)는 위치별 조건부 분포를 나열한 행렬이다. 결합분포로 읽으면 질량이 n이 되어 본문의 이상적 식과 맞지 않는다. 저자가 정의한 위치별 확률로 계산했다.
- 문제 분해 (로드맵) · 명시한 원 모형의 수학 질문에 남은 필수 분기 없음.
- [등록 질문](../problems/information-theoretical-measures-developmental-250523659.json) · [가정과 증인](../lean/BioProblems/Statements/BlastocystFateEntropy.lean) · [인증서](../certificates/information-theoretical-measures-developmental-250523659/certificate.json)
- 원문 SHA-256 `78a2d18f45b18f3890a38398aef77b16e0c675b1558d7619935677ac58e88c8c`

## 줄기세포 분화와 세포 간 신호 속도 · [regulative-differentiation-bifurcation-interac-07120545](https://bioproblems.org/api/problems/regulative-differentiation-bifurcation-interac-07120545)

**부분 해결** · [0712.0545](https://arxiv.org/abs/0712.0545) · OpenAlex 25회 · Sections 2–6, Eqs. 1, 4, 12 and Discussion, existing H1–H3

기존 세포·두 집단·영양 균형과 미해결 H3 전체를 유지한다. τ>0에서 균질 및 이질 집단의 안정성과 진동, 공간 확산, 다유전자 전역 유인 영역까지 묻는다. 새 분석은 원문의 단일 신호와 명시한 확산 확장에 구분해 적용한다.

τuᵢ′=uᵢ²/(K²+v²+uᵢ²)−uᵢ+A | v′=Σg(uᵢ,v)−v

**판정**  기존 평형 분석을 유한한 시간 척도까지 확장했다. 두 집단이 모두 안정한 바깥 가지에 있으면 신호 지연을 별도로 넣지 않은 모형에서 임의의 양의 τ에 대해 국소적으로 안정하다.

### 별도 수학 논증

평형에서 τ를 곱한 세포식의 자기 미분을 aᵢ, 신호 미분을 −bᵢ라 하자. 신호식의 세포 미분 gᵢ≥0, 자체 미분 −r<0이다. 모형 II에서는 r=1이며 모형 III에서는 r=1+cᵥ₂Σ(1−Hᵢ)이다. H는 증가하는 힐 함수이고 bᵢ≥0이다. 고유값 z에 대한 식은 (τz−aᵢ)uᵢ=−bᵢv, (z+r)v=Σgᵢuᵢ이다. 모든 aᵢ<0이고 Re z≥0이라고 가정하면 모든 분모의 실수부가 양수다. v=0이면 모든 성분이 0이라 불가능하다. v를 소거하면 z+r+Σgᵢbᵢ/(τz−aᵢ)=0인데 좌변 실수부는 r 이상이다. 따라서 임의 개수의 안정 가지에서 τ를 늘리는 것만으로는 안정성을 잃지 않는다. 이는 평형 부근의 결과이다.

두 집단에서는 각 집단 내부 편차의 고유값이 aⱼ/τ이며 중복도는 집단 크기에서 1을 뺀 수이다. 평균과 신호의 차원은 3이다. Bⱼ=Nⱼgⱼbⱼ라 하면 특성식은 (τz−a₁)(τz−a₂)(z+r)+B₁(τz−a₂)+B₂(τz−a₁)이다. 전개 계수를 차례로 c₃,...,c₀라 할 때 c₃=τ²>0이고 세 나머지 계수 양수 및 c₂c₁>c₃c₀가 엄밀 안정의 필요충분조건이다. 양수 상태에서 등호는 (c₃z+c₂)(z²+c₁/c₃)로 인수분해된다. c₀=0이면 영근이다.

동일 세포에서는 B=ΣBⱼ로 놓으면 동기 모드가 τz²+(τr−a)z+B−ar=0이다. 순허수쌍은 a=τr, B=τ(r²+ω²), ω>0일 때만 있다. N>1이면 a>0에서 횡방향 불안정이 이미 존재한다. 별도 공간 확장에서 각 위치에 같은 두 변수와 국소 결합 B를 두고 신호만 확산시키면 음의 라플라시안 고유값 κ≥0에 대해 r을 r+Dκ로 바꾼다. a>0이고 균질 모드가 안정할 때 Dκ>B/a−r이면 실수 양근이 생기며 등호는 영근이다. 이 계산은 원문의 공유 신호를 공간 신호로 바꾼 경우에 한정된다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/RegulativeFateSpectrum.lean) · 동일 기울기의 특성식 분해, 외측 가지의 안정 부등식, 순허수근 조건과 확산 모드의 불안정 문턱
- [수치·기호 검증 (SymPy)](../certificates/regulative-differentiation-bifurcation-interac-07120545/verify.py) · 세포·신호 미분, 두 집단의 3차 특성다항식과 동일 기울기 환원, 기준 매개변수의 세 근
- 원문 대조 · 원문은 공간을 생략한다. 확산항은 기존 등록 질문에 맞춰 별도 명시한 확장이다. 원문의 평형식에서 새 오식은 확인되지 않았다.
- 문제 분해 (로드맵) · 기존 H3의 다유전자 비선형 전역 유인 영역과 공간적 패턴의 실제 발생, 임계 고유값에서의 분기 유형은 남아 있다.
- [등록 질문](../problems/regulative-differentiation-bifurcation-interac-07120545.json) · [가정과 증인](../lean/BioProblems/Statements/RegulativeFateSpectrum.lean) · [인증서](../certificates/regulative-differentiation-bifurcation-interac-07120545/certificate.json)
- 원문 SHA-256 `a7d2521ba5679a94053fccd1f8f51285a75ff2588648dc18fb9d4e08c7661fc7`

## 줄기세포 운명과 후성유전 되먹임 · [homeorhesis-waddington-landscape-epigenetic-fe-191211994](https://bioproblems.org/api/problems/homeorhesis-waddington-landscape-epigenetic-fe-191211994)

**부분 해결** · [1912.11994](https://arxiv.org/abs/1912.11994) · OpenAlex 44회 · Eqs. dx, dtheta, fixed_point and Fig. S1, trajectories A and B

β=40과 스위치 극한을 분리한다. 유한 N, a,v>0, θ(0)=0, 모든 부호 초기조건에서 발현과 후성유전의 상호작용이 고정점과 도달 가능한 운명 및 발달 경로의 강건성을 어떻게 바꾸는지 묻는다.

x′=tanh(β(Wx+θ+c))−x, W=J/√N | θ′=v(ax−θ)

**판정**  스위치 극한에서 각 운명이 안정해지는 정확한 문턱을 찾고 유한 기울기에서 그 근처의 안정 평형이 존재하는 충분조건을 구했다.

### 별도 수학 논증

v>0이므로 평형에서 θ=ax이다. 출력 i의 식은 xᵢ=tanh β(ΣⱼWᵢⱼxⱼ+axᵢ+cᵢ)이다. J의 두 행이 (0,1),(−1,0)이고 부호가 (1,1)이라면 행 합과 열 합은 부호가 반대이다. 예컨대 a=1/√2, c=0에서 첫 출력의 입력은 행 합을 쓰면 √2이고 열 합을 쓰면 0이다. 형식증명의 단위는 이 입력을 √2배 한 것이다.

불연속 부호 근사에서 s∈{−1,1}ᴺ가 엄밀히 자체 일관적일 필요충분조건은 a>maxᵢ[−sᵢ((Ws)ᵢ+cᵢ)]이다. 등호에서는 영 입력이 있어 엄밀한 부호 안정성이 없다. 엄밀한 내부에서는 스위치가 일정해 선형화의 대각 블록이 −I, −vI이고 국소적으로 안정하다. 모든 부호에 대한 문턱은 maxᵢ(Σⱼ≠ᵢ|Wᵢⱼ|+|cᵢ|−Wᵢᵢ)이다. 특정 i를 고른 뒤 sᵢ와 나머지 부호를 각각 최악의 방향으로 택하면 상한이 달성된다.

유한 β에서는 m=minᵢ sᵢ((Ws)ᵢ+asᵢ+cᵢ), L=maxᵢΣⱼ|Wᵢⱼ|라 하자. 0<ε<1과 h=m−(L+a)ε>0에 대해 2exp(−2βh)≤ε, 4βexp(−2βh)(L+a)<1이면 s를 중심으로 한 최대노름 ε 상자에서 고정점 사상이 자기 자신으로 가는 축소이다. 이는 1−tanh y≤2exp(−2y), sech²y≤4exp(−2y)에서 나온다. 그 안에 유일한 평형이 있다. 선형화 고유값 Re z≥0이면 θ 교란을 av/(z+v)배의 발현 교란으로 소거할 수 있다. |z+1|≥1인 반면 오른쪽 연산자 노름은 위 축소율 이하라 모순이다. 서로 다른 부호의 상자는 겹치지 않는다. 이 국소 결론은 θ=0에서 선택되는 운명의 개수를 보장하지 않는다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/FateEpigeneticCorners.lean) · 유한 응답의 엄밀한 범위, 부호 문턱의 동치, 행·열 혼동 반례와 올바른 선형 모드 특성식
- [수치·기호 검증 (SymPy)](../certificates/homeorhesis-waddington-landscape-epigenetic-fe-191211994/verify.py) · 포화 결손량, 고정 발현 시 후성유전 응답, 비대칭 행렬과 모드 행렬식
- 원문 대조 · 고정점 식은 j를 자유롭게 남긴 채 i를 합한다. 발현식의 출력 i를 고정하고 입력 j를 합산해야 한다. 유한 β에서 ±1은 포화 근사이다.
- 문제 분해 (로드맵) · θ(0)=0에서 모든 초기 부호의 도달 영역, 속도 변화에 따른 경로 분리와 재합류, 일반 연결망에서의 강건성 분류가 남는다.
- [등록 질문](../problems/homeorhesis-waddington-landscape-epigenetic-fe-191211994.json) · [가정과 증인](../lean/BioProblems/Statements/FateEpigeneticCorners.lean) · [인증서](../certificates/homeorhesis-waddington-landscape-epigenetic-fe-191211994/certificate.json)
- 원문 SHA-256 `25db142651362d8b348bb5cccf9804255ccb0a69d6426c06d026d86f4884a66c`

## 소아·성인 이매티닙 농도 예측의 정확도 · [published-population-pharmacokinetic-m-11523025011722](https://bioproblems.org/api/problems/published-population-pharmacokinetic-m-11523025011722)

**부분 해결** · [PMC12454585](https://pmc.ncbi.nlm.nih.gov/articles/PMC12454585/) · NIH iCite 2회 · Eqs. 1–6, Table 3, Fig. 1, prediction, simulation and Bayesian forecasting diagnostics

원 논문의 외부 표본 39명, 모약물 122개·대사체 100개 농도에서 양의 체중·관측 농도, 15개 원 모형과 보정 가능 모형, 대사체, 소아와 성인 하위군 및 세 진단 방식을 유지한다. 사전 문턱은 절대 MDPE≤15%, MDAPE≤30%, F20≥35%, F30≥50%이다.

CL=CL₀w^(3/4), V=V₀w, w=TBW/70 | PE=100(P−O)/O | RMSE²=Σ(P−O)²/N

**판정**  표 3의 모약물 원 모형 15개, 보정 13개와 대사체 2개가 모두 사전 기준을 놓친다. 보정 전후를 짝지을 수 있는 13개는 합산 RMSE가 모두 감소했다.

### 별도 수학 논증

체중비 w>0을 x⁴으로 표시하면 청소율과 분포용적의 비는 원래의 1/x배이다. w=1이면 불변이고 0<w<1이면 비가 증가한다. 이 등식만으로 농도 오차 개선을 예측할 수 없다. 각 관측 농도가 양수여야 PE가 정의된다.

표의 최저 MDAPE는 37.66%이다. 반올림이 ±0.5%포인트여도 30% 문턱을 넘으므로 나머지 지표의 반올림과 무관하게 전부 탈락한다. 원 모형에서 편향만 통과하는 것은 Demetri, He, Wang, Yamakawa 네 개다. 모든 보정 쌍에서 합산 RMSE가 감소하지만 예컨대 Demetri의 MDAPE는 47.36%에서 50.46%로 커진다.

같은 측정 단위와 표본 가중치라면 소아 비중 p, 두 군 평균제곱오차 A,B에서 합산 제곱오차 평균은 pA+(1−p)B이다. 0<p<1이면 소아 오차가 늘면서 합산값이 줄려면 성인 오차가 반드시 줄어야 한다. 동일 가중 예시로 (1,4)에서 (4,0)으로 바꾸면 합산 평균은 2.5에서 2로 감소한다. 실제 하위군에 대한 논문 그림을 합산값만으로 재현할 수 없는 이유다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ImatinibValidationEnvelope.lean) · 체중 보정 비율, 반올림에도 유지되는 탈락 조건, 하위군 오차 역전의 가능 범위
- [수치·기호 검증 (SymPy)](../certificates/published-population-pharmacokinetic-m-11523025011722/verify.py) · 표 3의 전체 30열 조합에서 네 기준 동시 충족 여부와 짝지은 RMSE, 원 모형 편향 통과 개수
- 원문 대조 · 표 3의 F20·F30은 0~1 비율이다. 본문 %와 단위를 맞춰 비교했다. 제곱근 오차가 낮아져도 절대 상대오차 순위는 다를 수 있다.
- 문제 분해 (로드맵) · 소아·성인 및 진단별 원 관측값, 모의 예측 구간과 25명의 베이지안 개별 예측을 독립 재산출하지 못했다.
- [등록 질문](../problems/published-population-pharmacokinetic-m-11523025011722.json) · [가정과 증인](../lean/BioProblems/Statements/ImatinibValidationEnvelope.lean) · [인증서](../certificates/published-population-pharmacokinetic-m-11523025011722/certificate.json)
- 원문 SHA-256 `9c6a10355dfe96c77d6378156e889aa48ad8ecc618f0c48b15ae15058fe78c2c`

## 시스타틴 C와 메토트렉세이트 청소율 예측 · [use-cystatin-based-gfr-40262026016184](https://bioproblems.org/api/problems/use-cystatin-based-gfr-40262026016184)

**부분 해결** · [PMC12960310](https://pmc.ncbi.nlm.nih.gov/articles/PMC12960310/) · NIH iCite 2회 · Eq. 1, Table 2, Covariate Model, supplementary Tables S2–S3

성인 림프종 80명, 두 구획 모형, 동일 자료와 양의 신장기능·알부민, 청소율의 개인차, 적합도와 개인 및 집단 예측 오차를 구분해 시스타틴 C 추가의 개선 여부를 판정한다. 농도와 잠재 청소율을 구별한다.

CL=11.8(G/76)^0.80(A/4)^0.69 | ΔOFV=OFV(new)−OFV(reference)

**판정**  신장기능 모형에 시스타틴 C를 함께 쓰면 표에 보고된 집단 로그농도 오차가 줄지만 개인별 오차는 같은 값으로 반올림된다. 청소율 자체의 예측 정확도는 이 표로 확정할 수 없다.

### 별도 수학 논증

G와 A가 양수일 때 로그 청소율 변화는 0.80Δln G+0.69Δln A이다. 따라서 같은 청소율을 주는 두 입력은 G비의 80승과 A비의 69승의 곱이 1인 경우 전부이다. 한 입력만 변화시키면 두 탄력도는 양수다. 이는 추정 신장기능이 실제 청소율을 더 잘 맞춘다는 명제와 독립적이다.

보충표 S2의 6~8번 모형에서 크레아티닌만 쓴 추정치와 두 지표를 함께 쓴 추정치의 목적함수 값 차이는 −61.2−(−22.1)=−39.1이다. 두 정보 기준도 감소한다. 8번에서 10번으로 갈 때 변화는 −82.3−(−61.2)=−21.1이다. 28.5에서 17로 감소한 크기를 처음 값으로 나누면 23/57이다. 이것을 분산 설명률로 해석할 근거는 없다.

보충표 S3에서 같은 두 신장기능 식의 집단 로그농도 RMSE는 0.75와 0.67이다. 양쪽에 0.005씩 반올림 오차를 허용해도 순서가 유지된다. 개인별 RMSE는 0.39로 같게 표시되며 0.389와 0.391은 어느 쪽에 배정하더라도 같은 표를 만든다. 임의의 두 예측 x<y의 제곱오차를 비교하면 참값 t가 중점보다 작을 때만 x가 이긴다. 동점은 중점이고 x=y이면 전 구간 동점이다. 따라서 보고된 농도 적합도와 청소율 참값에 대한 비교를 분리했다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/CystatinClearanceScore.lean) · 제곱오차의 개선 문턱과 순위 역전, 적합도 차이의 부호, 개인차 감소의 절대량과 상대량, 로그 좌표 등고선
- [수치·기호 검증 (SymPy)](../certificates/use-cystatin-based-gfr-40262026016184/verify.py) · 식 (1)의 두 탄력도, 보충표 S2와 S3의 반올림 허용 비교, 오차차의 인수분해
- 원문 대조 · 알부민 추가 시 본문 21.1은 개선 폭이다. 보충표 S2의 부호 있는 변화는 −21.1이다. 28.5%에서 17%로의 변화는 11.5%포인트이다.
- 문제 분해 (로드맵) · 청소율 참값과 같은 대상의 외부 예측 오차 또는 그에 준하는 식별 자료, 개인별 성능 차이의 불확실성은 남는다.
- [등록 질문](../problems/use-cystatin-based-gfr-40262026016184.json) · [가정과 증인](../lean/BioProblems/Statements/CystatinClearanceScore.lean) · [인증서](../certificates/use-cystatin-based-gfr-40262026016184/certificate.json)
- 원문 SHA-256 `a0de49176048e68b7385438a46645f8e8899df2adfac0f5981d796c8ba280279`
