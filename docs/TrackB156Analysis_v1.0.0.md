# Track B 수리 검증 기록

판정은 등록된 질문의 범위에 따른다. 표본에서 얻은 모수 추정치와 모형의 수학적 성질을 구분한다. 인용 수는 조회 시점의 Europe PMC 또는 OpenAlex 집계다.

## 다능성 세포의 후성유전 상태 전환과 이력현상 · [bifurcation-epigenetics-implications-developme-14012749](https://bioproblems.org/api/problems/bifurcation-epigenetics-implications-developme-14012749)

[Bifurcation in epigenetics: implications in development, proliferation and diseases](https://arxiv.org/abs/1401.2749) · 1401.2749 · Model, Eqs. e1–e2 and ma1–ma2, Asymmetry and cusp catastrophe, Figs. 1–2 · [인용 47회](https://openalex.org/W1998330230)

**완전 증명** · 기존 분기 결과 재검증과 임계값 자체의 안정성 보정

### 등록 질문과 범위

We also find that the dynamical system exhibits a critical point and displays, in presence of asymmetries in recruitment, a bifurcation diagram with hysteresis.

양의 전환율과 비음 모집률에서 대칭·비대칭 평균장 평형 전부, 임계점과 안정성, 두 접힘을 지나는 준정적 이력과 유한 크기 확률모형의 차이를 판정한다.

x′=(1+ax)(1−x−y)−(1+by)x, y′=(1+by)(1−x−y)−(1+ax)y

### 결론

평균장에서는 두 모집률이 모두 기저 전환율의 세 배를 넘는 영역 안에서만 이력현상이 생긴다. 두 비가 정확히 3이면 중심은 여전히 점근 안정하다. 불안정해지는 것은 대칭 비가 3을 넘은 뒤다.

### 별도 수학 논증과 원문 대조

기저율 k₀>0으로 시간을 재고 a=εA/k₀, b=εI/k₀≥0으로 둔다. U=1−x−y, A=1+ax, B=1+by라 쓰면 네 사건에서 x′=AU−Bx, y′=BU−Ay이다. 세 경계 x=0, y=0, U=0에서 벡터장은 밖을 향하지 않고 꼭짓점까지 포함해 경계 평형은 없다. 닫힌 삼각형에서 해는 유일하고 모든 양의 시간에 존재한다. 내부 평형에서는 t=A/B>0, x=tU, y=U/t이므로 D=t²+t+1에 대해 (x,U,y)=(t²,t,1)/D이다. 역으로 두 우변에 대입하면 (−t,1)P(t)/D²이고 P=t³−at²+bt−1이다. 비양수에는 근이 없다.

야코비안의 행은 (aU−A−B,−A−bx), (−B−ay,bU−A−B)이다. a=(tB−1)D/t²와 b=(B−1)D를 넣으면 행렬식은 BP′, 대각합은 −B(t+1)−t−1/t이다. 단순근 하나면 안정하고 세 개면 왼쪽과 오른쪽은 안정, 가운데는 안장점이다. 판별식 a²b²−4(a³+b³)+18ab−27의 부호가 양이면 세 단순근, 음이면 한 실근이다. 양의 함수 1/(AB)를 곱한 흐름의 발산은 −1/B−1/A²−1/A−1/B²<0이다. 단순연결 내부에서 폐궤도와 고리형 분리궤도가 배제된다. 경계에는 완전한 불변 궤도가 없으므로 평형이 하나인 구간에서는 모든 초기 상태가 거기로 수렴한다.

b를 고정하면 평형 곡선 a(t)=t+b/t−1/t²의 도함수는 (t³−bt+2)/t³이다. 접힘은 b=t²+2/t 및 a=2t+1/t²에서만 발생한다. b(t)는 t=1까지 감소하고 그 뒤 증가한다. 최솟값 3과 양끝의 무한대 극한 때문에 b<3이면 접힘이 없고 b>3이면 t₋<1<t₊ 두 점이 있다. a−b=−(t−1)³(t+1)/t²이므로 a(t₊)<b<a(t₋)이다. 두 a도 3보다 크다. 접힘에서 P(z)=(z−t)²(z−1/t²)이고 Pₐ=−t², Pₜₜ=2(t³−1)/t²가 0이 아니다. 평형 좌표의 t 미분은 0이 아니며 다른 고유값은 음수다. 따라서 이중근에서 한쪽만 끌어당기는 안장점·마디점 합체가 일어난다. 더 직접적으로, t를 평형좌표의 국소 매개변수로 쓰면 영 고유벡터는 (x′(t),y′(t))의 부호 (+,−)를 갖는다. 왼쪽 영 고유벡터도 두 비대각 성분이 음이어서 (+,−)로 잡을 수 있다. a 방향 변화 (xU,−xy)와 그 내적이 양수다. 평형 곡선을 두 번 미분해 이 왼쪽 벡터를 곱하면 이차항이 0이 아님도 따른다.

자화 m=x−y=(t²−1)/D는 t에 대해 엄격히 증가한다. a를 낮은 값부터 단계별로 올려 매번 평형을 따라가면 낮은 안정 가지는 a(t₋)에서 끝난다. 그 직후에는 높은 안정 평형만 남는다. 되돌아오면 a(t₊)에서 반대로 전환한다. 접힘 자체에서 정확히 평형에 놓인 경우는 다음 매개변수 변화 전까지 멈춘다. 이는 Fig. 2의 준정적 이력이다. 임의 속도로 바꿀 때의 지연시간을 주장하지 않는다.

대칭 a=b=c이면 P=(t−1)(t²+(1−c)t+1)이고 c>3에서만 추가 두 상태 m²=(c+1)(c−3)/c²가 존재한다. c=0도 이차식에 양근이 없다. b=3이면 a(t)−3=(t−1)³/t²이다. a=b=3일 때 선형화 고유값은 0,−6이므로 선형화만으로 안정성을 정할 수 없다. h=x+y−2/3에 대해 h′=−6h−9h²/2+3m²/2, m′=−3hm이다. V=h²+m²/2의 도함수는 −(12+9h)h²≤−6h²이다. 삼각형은 콤팩트하고 h=0에서 m≠0이면 h′>0이다. 따라서 도함수가 0인 집합의 최대 불변 부분은 원점뿐이어서 라살 불변원리로 전역 점근 안정이다. Fig. 1 앞의 임계점에서 불안정하다는 표현을 등호까지 포함해 읽으면 이 점이 반례다.

유한 n에서 사건 하나가 바꾸는 m은 ±1/n이다. ±1은 개수 차이에 해당한다. n=10에서 U 한 개가 A로 바뀌면 m은 0.1만 증가한다. 기저율이 양수이므로 모든 상태가 전체 U 상태를 거쳐 연결되고 유한 연속시간 마르코프 연쇄에는 유일한 정상분포가 있다. 장기 확률분포의 두 봉우리와 두 개의 불변분포를 구분해야 한다. 근사 정상밀도 누적 적분은 물리 구간 [−1,1] 안의 기준점 0으로 시작해 정규화할 수 있다. 분기와 별개인 평균 전환시간 근사의 오차 추정은 이번 판정에 포함하지 않았다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/ChromatinRecruitmentCusp.lean) · 평형의 삼차식 환원, 양근, 접힘의 필요충분조건과 순서, 대칭 인수, 임계점 소산 부등식과 사건 단위

[비공허성](../lean/BioProblems/Statements/ChromatinRecruitmentCusp.lean) · 두 비가 3인 점에서 정규화한 평형비 1은 삼중근이다. 모집률 비 17/4와 5에서는 2가 이중근이고 1/4이 나머지 근이다.

[수치·기호 검증 (SymPy)](../certificates/bifurcation-epigenetics-implications-developme-14012749/verify.py) · 야코비안의 행렬식·대각합, 판별식, 임계 고유값과 에너지 도함수를 독립적으로 대조했다.

[검증 인증서](../certificates/bifurcation-epigenetics-implications-developme-14012749/certificate.json) · [등록 원본과 검증 범위](../problems/bifurcation-epigenetics-implications-developme-14012749.json)

## 간 재생 때 담관 전구세포 집단의 크기 변화 · [heterogeneity-stochastic-growth-regula-7554elife15034](https://bioproblems.org/api/problems/heterogeneity-stochastic-growth-regula-7554elife15034)

[Heterogeneity and stochastic growth regulation of biliary epithelial cells dictate dynamic epithelial tissue remodeling](https://pmc.ncbi.nlm.nih.gov/articles/PMC4951195/) · PMC4951195 · Figs. 4, 6 and 7a–f, Modeling and parameters · [인용 94회](https://europepmc.org/article/MED/27431614)

**부분 해결** · 기존 확률 모형을 독립적으로 해석한 부분 결과

### 등록 질문과 범위

Dynamic remodeling of the intrahepatic biliary epithelial tissue plays key roles in liver regeneration, yet the cellular basis for this process remains unclear.

세포 상태별 분열과 소실, 지연 개시, 단일 세포 유래 집단 크기 분포와 유지 임계조건을 구하고 고정 줄기세포 계층과 확률적 유지의 구별을 검토한다.

P(PP)=r(1+s), P(PQ)=1−2r, P(QQ)=r(1−s)

### 결론

분열 세포가 같은 상태를 유지하는 편향에서 클론의 크기 분포와 소멸확률을 구했다. 같은 성장률을 만드는 서로 다른 세포 운명 조합이 존재한다.

### 별도 수학 논증과 원문 대조

Fig. 7a에서 P는 증식, Q는 휴지다. 0≤p,m,l≤1, 0≤r≤1/2, −1≤s≤1에서 P가 하루 만에 남기는 세포의 이변량 확률생성함수는 f=(1−m)x+m[r(1+s)x²+(1−2r)xy+r(1−s)y²]이고 Q에서는 g=l+(1−l)y이다. 자손 독립성을 가정한다. F₀=x, G₀=y부터 Fₙ₊₁=f(Fₙ,Gₙ), Gₙ₊₁=g(Gₙ)로 정하면 pFₙ(z,z)+(1−p)Gₙ(z,z)에서 zᵏ의 계수가 k개인 클론의 정확한 확률이다. 0개도 포함한다. 관측이 살아남은 클론에 한정되면 양수 부분을 1−Pr(0)으로 나눠야 한다. 이 분모가 0이면 조건부 분포는 없다. 처음 6일을 성장 개시 전으로 놓는 적합에서는 n=max(관찰일−6,0)이다. Fig. 7f의 p=0.465와 증식 세포로만 시작하는 7d의 p=1은 다르다.

α=1+2mrs, β=1−l, γ=m(1−2rs)로 두면 평균 Pₙ=pαⁿ, Qₙ=(1−p)βⁿ+pγΣⱼ₌₀ⁿ⁻¹αʲβⁿ⁻¹⁻ʲ이다. 빈 합은 0, α≠β일 때 합은 (αⁿ−βⁿ)/(α−β), 같고 n>0이면 nαⁿ⁻¹이다. P 계통은 f(x,1)의 0에서 출발하는 반복의 극한인 최소 비음 고정점으로 소멸한다. 연속성과 단조성으로 최소성이 따른다. mr=0이면 P가 정확히 하나 남아 소멸하지 않는다. mr>0에서 s≤0이면 소멸확률 1, s>0이면 (1−s)/(1+s)다. l>0이면 최종 P 소멸 후 유한한 Q도 결국 사라지므로 전체 소멸확률은 1−p+pPr(P 소멸)이다. l=0이면 세포 총수는 줄지 않는다.

캡션의 일괄 소실을 분열 전 모든 상태에 적용하면 f를 l+(1−l)f로 바꿔야 한다. α,γ도 각각 β배가 된다. 이때 x−1을 제외한 고정점 인자는 βmr((1+s)x−1+s)−l이다. βmr(1+s)>0이면 두 번째 근과 1 중 작은 값이 소멸확률이고, 그 계수가 0이면 P가 반드시 하나 남는 경우를 제외하고 1이다. 예컨대 r=0.15,s=0.06과 r=0.3,s=0.03은 같은 평균을 주면서 자손 분산이 다르다. 그림과 캡션의 적용 대상 차이 때문에 실제 계층을 평균 하나로 확정할 수 없다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/BiliaryCloneFates.lean) · 세 분기 확률의 범위와 합, 소멸 고정점, 서로 같거나 다른 성장인자에 대한 유한 합, 공통 소실 변형

[비공허성](../lean/BioProblems/Statements/BiliaryCloneFates.lean) · Fig. 7의 양의 편향을 대입하면 증식 계통의 소멸확률은 47/53이다. 이는 휴지 세포에만 소실 화살표가 있는 모형에 해당한다.

[수치·기호 검증 (SymPy)](../certificates/heterogeneity-stochastic-growth-regula-7554elife15034/verify.py) · 한 단계 생성함수, 자손의 평균행렬, 초기 5개 시점의 평균과 보고 편향을 확인했다.

[검증 인증서](../certificates/heterogeneity-stochastic-growth-regula-7554elife15034/certificate.json) · [등록 원본과 검증 범위](../problems/heterogeneity-stochastic-growth-regula-7554elife15034.json)

### 문제 분해 (로드맵)

실제 담관에서 휴지 세포의 재진입, 상태별 사망과 고정 계층의 유무를 종단 계보 자료에서 구별해야 한다.

## 종양 이질성 점수와 생존의 관계가 분석법에 따라 달라지는 이유 · [distribution-based-measures-tumor-41598018291547](https://bioproblems.org/api/problems/distribution-based-measures-tumor-41598018291547)

[Distribution-based measures of tumor heterogeneity are sensitive to mutation calling and lack strong clinical predictive power](https://pmc.ncbi.nlm.nih.gov/articles/PMC6065409/) · PMC6065409 · Methods Eqs. (1)–(3),(8)–(10), Figs. 3 and 5 · [인용 17회](https://europepmc.org/article/MED/30061557)

**완전 증명** · 논문 자체의 부정적 결과 재검증과 인쇄식의 독립 보정

### 등록 질문과 범위

It remains unknown whether the relationship of heterogeneity and clinical outcome is robust to these variations.

원문의 세 변이 판정법에서 생존 연관성의 강건성, 선형 종양 진화 모형의 전 중립분율과 검출 하한에서 점수의 식별성, 이산 분포 거리와 경계 조건을 검증한다.

MATH=100 MAD/median, F(f)=ν(1/fmin−1/f)/2, ν=2wfmin/(1−2fmin)

### 결론

원문에 실린 생존 유의성 판정은 변이 판정법에 따라 달라진다. 선형 진화 모형에서는 서로 다른 분포가 같은 이질성 점수를 만들 수 있다. 식 (2)의 절댓값 위치와 대장암 유의성 서술에도 불일치가 있다.

### 별도 수학 논증과 원문 대조

세 변이 판정법을 바꿔도 같은 암종에서 생존 연관성의 판정이 유지되는지가 질문이다. Fig. 3A에서 난소암은 SomaticSniper에서만 표시된다. 본문은 그 값이 0.02이며 세 방법에서 모두 유의한 암종은 자궁내막암뿐이라고 보고했다. 다중검정 보정 후에도 자궁내막암의 세 방법 중 두 개만 남는다. 따라서 논문에서 비교한 판정의 보편적 불변성은 성립하지 않는다. 대장암 예시의 p=0.07은 0.05보다 크다. 표기된 값을 보존하면 해당 예시는 유의하지 않다. 원자료 재계산 없이 이를 다른 값으로 바꾸지 않았다. 결론은 이 모순과 무관한 두 비교에 근거한다. 이는 전체 환자의 원시 서열이나 예후를 새로 추정한 결과가 아니다.

식 (9)의 u=fmin∈(0,1/2), w∈[0,1]에서 연속부의 질량은 w, 끝점 1/2의 원자 질량은 1−w다. 누적분포가 처음 1/2에 도달하는 하측 중앙값을 쓴다. w≤1/2이면 중앙값은 1/2이고 중앙절대편차 d는 0이다. 등호에서도 연속부는 열린 끝점에 이르기 전에는 1/2에 도달하지 않는다. w>1/2에서는 ν=2wu/(1−2u)와 φ=νu/(ν−u)로 두면 F(φ)=1/2이다. 두 끝점 안에서는 중심 φ, 반폭 d의 질량이 νd/(φ²−d²)이다. d=φ−u까지 가면 아래쪽 절반은 모두 들어오므로 그보다 먼저 절반에 도달하거나 위쪽 원자가 들어온다. d=1/2−φ에서는 위쪽 절반 전체가 들어온다. 따라서 d=min{1/2−φ,√(ν²+φ²)−ν}이다. 척도 보정 점수는 148.26d/φ이다.

j=w−1/2일 때 원자 쪽 반폭을 이차식 d²+2νd−φ²에 넣은 값은 (8uj²+j−u)/(4(j+u))이다. 양의 근은 (√(1+32u²)−1)/(16u)이고 0과 1/2 사이이다. 그 전에는 φ=(j+1/2)u/(j+u)가 엄격히 감소하므로 점수가 증가한다. 그 후에는 ν/φ=2(j+u)/(1−2u)가 증가하고 √(1+z²)−z는 z≥0에서 감소하므로 점수도 감소한다. 두 가지가 경계에서 일치하며 w=1도 포함한다. w≤1/2의 서로 다른 두 연속부 질량만으로도 점수가 시나리오를 식별하지 못함이 증명된다.

식 (2)의 단위 간격 구간 질량 차이를 δⱼ라고 하자. i번째 절단면을 지나야 하는 순이동량은 Σⱼ≤ᵢδⱼ이다. 양방향 이동의 합은 그 절댓값 이상이며 왼쪽부터 양쪽 누적질량의 같은 분위수를 짝지으면 각 절단면에서 역방향 교차가 없어 동시에 등호가 된다. 따라서 거리는 Σᵢ₌₁ᴺ⁻¹ abs(Σⱼ≤ᵢδⱼ)이다. 구간 중심의 실제 간격으로 잴 때는 0.025를 곱한다. (1,0,0)과 (0,1,0)에서 내부에 절댓값을 둔 인쇄식은 1+2=3을 주지만 최소 비용은 1이다. 이 오식으로 실제 분석 코드까지 틀렸다고 단정할 근거는 없다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumorMathCalling.lean) · 중앙값과 구간질량, 중앙절대편차의 내부 해와 분기식, 세 구간의 절단면 수송량 및 유의수준 반례

[비공허성](../lean/BioProblems/Statements/TumorMathCalling.lean) · 검출 하한 0.1에서 중립분율 1/4과 1/2는 다른 분포를 만들지만 두 점수는 0이다. 세 구간에서 한 칸 옮긴 질량 1의 거리가 인쇄식으로는 3이다.

[수치·기호 검증 (SymPy)](../certificates/distribution-based-measures-tumor-41598018291547/verify.py) · 분포 정규화와 중앙값 경계, 이차식, 점수의 전환식과 누적 거리 반례를 검산했다.

[검증 인증서](../certificates/distribution-based-measures-tumor-41598018291547/certificate.json) · [등록 원본과 검증 범위](../problems/distribution-based-measures-tumor-41598018291547.json)

## 종양 주위 콜라겐 방향과 면역세포 침투 · [spatial-interactions-modulate-tumor-41540024004381](https://bioproblems.org/api/problems/spatial-interactions-modulate-tumor-41540024004381)

[Spatial interactions modulate tumor growth and immune infiltration](https://pmc.ncbi.nlm.nih.gov/articles/PMC11442770/) · PMC11442770 · Methods Eqs. (1)–(7),(12)–(14), Fig. 4 and collagen migration · [인용 25회](https://europepmc.org/article/MED/39349537)

**부분 해결** · 공간 모형의 국소 필요충분조건과 인쇄식 보정

### 등록 질문과 범위

It is hypothesized that patterns of collagen evolve as a mechanism of immune escape, but the exact nature of immune-collagen interactions is poorly understood.

공간 상호작용 범위, 밀도와 섬유 방향이 성장·소멸 및 침투에 미치는 영향과 집단 효과를 구분한다.

K(r)=ε(1−H(R−r)), G₁=γu₁₁(u₁₁−L)(C−u₁₁)−bu₁₁u₁₂, C⃗=(1−D)J⃗

### 결론

종양세포의 국소 증가가 불가능한 면역 밀도 경계와 콜라겐 방향의 상쇄 조건을 구했다. 인쇄된 계단함수는 본문이 설명한 이웃 범위를 뒤집는다.

### 별도 수학 논증과 원문 대조

통상의 H(z)=1[z≥0]이면 식 (3)의 1−H(R−r)는 외부를 선택한다. H(0)의 선택과 무관하게 r=1,3과 R=2가 반례다. 초점 자신을 제외한 닫힌 이웃을 택하려면 0<r≤R의 지시함수를 실제 이웃 수로 나눈다. 경계에서 잘린 격자에는 실제 개수를 다시 세며 빈 집합에는 정규화된 평균이 존재하지 않는다. 이때 0을 반환하려면 별도 규약이 필요하다. 비어 있지 않을 때 정규화된 평균은 입력의 최솟값과 최댓값 사이에 있다.

식 (6)에서 u=u₁₁>0, v=u₁₂≥0, γ,b>0, C≥L일 때 4G₁/u=γ(C−L)²−4bv−γ(2u−L−C)²이다. 첫 두 항의 합이 음수면 감소하고 0이면 중점에서만 정지한다. 양수이면 (L+C±√((C−L)²−4bv/γ))/2 사이에서만 증가한다. u=0이면 G₁=0이다. b=0이면 면역 항이 사라지고 γ=0이면 포식 항만 남는다. 식 (7)에서 g를 상수로 읽으면 u₂₂>0일 때 gb u₂₁>d가 증가와 동치이고 u₂₂=0이면 정지한다. 식 (5)의 양의 시간 간격에서 현재 상태가 상한이면 양의 증가가 잘리고 하한이면 음의 감소가 잘린다. 국소 변화량이 0인 것과 전체 종양의 소멸은 구분해야 한다.

식 (12)–(14)의 가중 방향 신호는 단위벡터 J에 대해 크기가 1−D다. 밀도의 역수로 읽으면 D=1/2에서 2가 되어 식의 1/2와 다르고 D=0에서 정의되지 않는다. 정규화 평균의 크기는 1−D의 평균 이하이고, 균일한 밀도에서도 반대 방향이 반씩이면 0이다. 90도 회전을 모든 벡터에 공통 적용하면 크기는 보존되지만 경계를 통과하는 법선 성분은 달라진다. 축만 측정했다면 J와 −J가 같은 관측을 만들어도 유입 부호가 바뀐다. 별도의 방향 선택과 접착·반발까지 포함하지 않고는 면역 회피를 결정할 수 없다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/CollagenKernelDirection.lean) · 잘못된 지지집합 반례와 보정 필요충분조건, 국소 성장 상한, 면역 증가 부호, 반대 방향 상쇄

[비공허성](../lean/BioProblems/Statements/CollagenKernelDirection.lean) · 반지름 2에 거리 1인 점은 인쇄식에서 빠지고 거리 3인 점은 포함된다. 반지름 1과 1.8의 보정 이웃은 각각 4개와 8개다.

[수치·기호 검증 (SymPy)](../certificates/spatial-interactions-modulate-tumor-41540024004381/verify.py) · 격자 이웃 수, 완전제곱식, 면역 임계값, 방향과 밀도의 구별을 확인했다.

[검증 인증서](../certificates/spatial-interactions-modulate-tumor-41540024004381/certificate.json) · [등록 원본과 검증 범위](../problems/spatial-interactions-modulate-tumor-41540024004381.json)

### 문제 분해 (로드맵)

원문 공간 모형에서 실제 방향 선택 규칙과 경계조건을 반영한 집단 침투·종양 소멸 여부를 판정해야 한다.

## 근육 줄기세포를 누르는 힘과 휴지 상태 · [mechanical-compression-creates-quiesce-42003023044112](https://bioproblems.org/api/problems/mechanical-compression-creates-quiesce-42003023044112)

[Mechanical compression creates a quiescent muscle stem cell niche](https://pmc.ncbi.nlm.nih.gov/articles/PMC9839757/) · PMC9839757 · Methods Eqs. (1)–(10), Supplementary Figs. 3 and 6 · [인용 30회](https://europepmc.org/article/MED/36639551)

**부분 해결** · 기하학적 체적식 복원과 작은 압입 근사의 검토

### 등록 질문과 범위

While ECM elasticities have been shown to affect MuSC's renewal, the significance of apical compression remains unknown.

체적 보존을 전제로 위쪽 압박과 곡률·막 장력·힘 사이의 관계 및 세포 운명에 미치는 영향을 검토한다. 반구와 작은 압입의 범위를 구분한다.

V₀=2πR₀³/3, E=∫T dA−∫ΔP dV, F=(ΔP+λV/A)−T div n

### 결론

축대칭 세포의 부피 보존식을 복원했다. 힘을 압력과 비교할 때는 접촉 면적이 필요하며 세포의 높이가 줄었다는 정보만으로 막 장력이 정해지지 않는다.

### 별도 수학 논증과 원문 대조

양의 매끄러운 반지름 R(θ)로 표시되는 별 모양 상반부에서 ρ=R sinθ, z=R cosθ이다. z가 감소하는 형상에서 원판 부피는 −πρ²dz다. 따라서 적분함수는 πR² sin²θ(R sinθ−R′ cosθ)다. 이 식을 π로 나눈 것의 세 배에 (R³ sin²θ cosθ)′를 더하면 2R³ sinθ이다. 양끝에서 경계항은 사라지므로 V=(2π/3)∫R³sinθ dθ가 된다. 이 마지막 식은 구면 좌표의 방사 적분으로도 얻으므로 z의 단조성이 없어도 별 모양 조건 아래 유효하다. 변화 δV=2π∫R²δR sinθ dθ이다.

PMC 식 (3)에는 R²θ와 중복된 sin, cos가 나타난다. 상수 R=1에서 θ sinθ로 읽으면 적분값 1이다. θ sin(sinθ)로 중첩해도 0≤x≤1에서 sin x≥x−x³/6≥5x/6이므로 적분값은 적어도 5/6이다. 어느 쪽도 ∫sin³θ=2/3을 주지 않는다. 보정식은 위의 두 기하학적 유도로 고정했다. 출판 변환 과정의 오류인지 저자 계산에도 있었는지는 미확정이다.

반구에서 곡률의 합은 2/R이고 2πTR²−2πΔPR³/3의 R 미분을 2πR²로 나누면 2T/R−ΔP다. ΔP를 모르면 양쪽을 같은 비로 바꾸어도 평형은 보존된다. 식 (8)의 우변을 압력 단위로 해석하면 균일한 평면 접촉에서는 면적을 곱하고 일반적으로 법선 투영을 적분해야 총힘을 얻는다. 반축 r,r,h인 반타원체는 r²h=R₀³이므로 높이 감소 시 r>R₀이다. 이는 기하 예시이며 원문의 높이 대비 10% 미만 압입을 넘는 외삽이나 실제 형상에 대한 가정은 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/MuscleDomeConstraint.lean) · 원판 적분과 경계 도함수, 반구의 두 원시함수와 끝점, 구면 힘 평형 및 타원체 폭의 증가

[비공허성](../lean/BioProblems/Statements/MuscleDomeConstraint.lean) · 반지름 1인 반구에서 체적을 π로 나누면 2/3이다. 식 (3)의 θ를 단순 곱으로 두고 중복 삼각함수만 정리하면 1이 된다.

[수치·기호 검증 (SymPy)](../certificates/mechanical-compression-creates-quiesce-42003023044112/verify.py) · 변수 반지름의 부분적분 항, 두 정적분, 타원체 부피와 구면 에너지 미분을 계산했다.

[검증 인증서](../certificates/mechanical-compression-creates-quiesce-42003023044112/certificate.json) · [등록 원본과 검증 범위](../problems/mechanical-compression-creates-quiesce-42003023044112.json)

### 문제 분해 (로드맵)

원문 압입 경계값 문제의 접촉 조건과 장력 추정의 유일성, 압박이 휴지 상태를 유도하는 인과 경로를 함께 검증해야 한다.

## 연령별 옥시코돈 대사와 간 청소율 추정 · [metabolism-oxycodone-hepatocytes-diffe-fphar201100087](https://bioproblems.org/api/problems/metabolism-oxycodone-hepatocytes-diffe-fphar201100087)

[Metabolism of oxycodone in human hepatocytes from different age groups and prediction of hepatic plasma clearance](https://pmc.ncbi.nlm.nih.gov/articles/PMC3251796/) · PMC3251796 · Calculation of in vitro clearance, Prediction of hepatic plasma clearance, Tables 1–3 · [인용 12회](https://europepmc.org/article/MED/22291644)

**부분 해결** · 기존 약동학 모형의 식별성 및 민감도 정리

### 등록 질문과 범위

It is extensively metabolized in the liver in adults, but the maturation of metabolism is not well understood.

연령별 대사 차이를 농도 감소와 간 혈류·유리 분율·세포수 환산으로 분리할 조건과 혈액 대 혈장 농도비 1 및 1.3의 영향, 생후 성숙의 식별성을 평가한다.

C(t)=C₀ exp(−kt), CLH=QfuI/(Q+fuI/R), R=CB/CP

### 결론

원문의 간 청소율 모형에서 혈액 대 혈장 농도비를 1에서 1.3으로 바꿨을 때 예측치의 상대 증가가 0과 30% 사이임을 증명했다. 단일 관측으로 대사 성숙을 분리할 수 없다.

### 별도 수학 논증과 원문 대조

Ct=C₀exp(−kt)에서 양의 농도를 서로 다른 두 시점에 정확히 알면 k는 로그 농도 감소량을 시간 차로 나눈 값이다. 실제 중복 관측에 사용한 비선형 적합과 구분한다. 원문은 용적 350을 초기 세포 수 0.35백만으로 나눈 뒤 k를 곱하고 배양액 유리 분율 0.9로 나눴다. 이를 간세포 수와 단위에 맞춰 환산한 양을 I라 한다. 혈장 유리 분율 f=0.59는 배양액 분율과 다르다.

Q>0, R=혈액/혈장 농도비>0, X=fI≥0, Y=QR로 두면 원식은 H=XY/(X+Y)다. X>0이면 1/H=1/X+1/Y이고 X−H=X²/(X+Y), Y−H=Y²/(X+Y)다. 양의 인수 각각에 대해 엄격히 증가하며 다른 인수를 무한대로 보낼 때 상한에 접근한다. X=0이면 H=0이고 비율 비교는 정의되지 않는다. 양의 H와 주어진 Y에서 해는 H<Y일 때만 X=HY/(Y−H)로 유일하다. H=Y에는 유한한 해가 없다. R을 1에서 1.3으로 바꾸면 비는 13(Q+X)/(13Q+10X)이므로 위 경계가 모두 날카롭다. 1.3은 논문에서 민감도 검토에 쓴 동물 자료 값이다.

f와 I의 역비례 변경, 또는 Q와 R의 역비례 변경은 허용 범위 안에서 H를 보존한다. 연령이 달라도 두 역수의 합이 같으면 예측 청소율도 같다. Fig. 3의 생후 3일 공여자에게는 선행 약물 노출이 있었고 생후 5개월 공여자의 낮은 농도 조건은 추정이 제한되었다. 따라서 대사 성숙 곡선을 이 수학식만으로 복원할 수 없다. 확인한 식의 분모는 원문 MathML 안쪽 분수까지 읽었으며 여기서 추가 부호 오류는 발견하지 않았다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/OxycodoneHepaticScaling.lean) · 원식 환원, 역수 항등식, 엄밀한 양쪽 상한, 단조성, 역산 가능 조건과 두 농도비 비교

[비공허성](../lean/BioProblems/Statements/OxycodoneHepaticScaling.lean) · 유리 분율 0.59, 환산한 내인성 청소율과 혈류를 각각 1로 두면 계산 예의 청소율은 59/159다.

[수치·기호 검증 (SymPy)](../certificates/metabolism-oxycodone-hepatocytes-diffe-fphar201100087/verify.py) · 지수 감소의 로그 기울기, 네 입력의 편미분, 두 상한까지의 차이와 불변 변환을 검산했다.

[검증 인증서](../certificates/metabolism-oxycodone-hepatocytes-diffe-fphar201100087/certificate.json) · [등록 원본과 검증 범위](../problems/metabolism-oxycodone-hepatocytes-diffe-fphar201100087.json)

### 문제 분해 (로드맵)

연령별 대사 성숙을 공여자별 차이, 선행 약물과 세포수 및 혈류 환산 불확실성에서 분리해야 한다.
