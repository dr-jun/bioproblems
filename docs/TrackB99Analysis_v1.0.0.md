# Track B 제99차 수학 검증

기존 질문과 수학적 범위를 보존했다. 상태는 원문 모형에 대한 판정이다. 임상 효과나 치료 권고로 확대할 수 없다. 기존 결과의 독립 재검증과 추가 분석이며 저자가 남긴 추측의 최초 풀이로 집계하지 않는다.

## 콜라겐 밀도에 따른 종양 구형체 형성 · [extracellular-matrix-density-regulates-nalpcbi1008764](https://bioproblems.org/api/problems/extracellular-matrix-density-regulates-nalpcbi1008764)

**부분 해결** · [PMC7968691](https://pmc.ncbi.nlm.nih.gov/articles/PMC7968691/) · NIH iCite 46회 · Eqs. (1)–(13), Fig. 2, Table 1, single and multicell simulations

세 농도에서 단일세포 24시간 이동과 7일 증식·사멸·응집을 함께 고려한다. 양의 점성, 원문 균일 난수와 힘, 상호작용 반경, 산소와 세포 주기의 영향을 유지한다.

μv = ΣFᵢⱼ + F(x)e | F(x) = 1.56x³+3.27x²+0.07x+0.06 | Fₐ = 7.2(1−d/A)², Fᵣ = 380(1−d/R)² (각 반경 안)

**판정**  고립된 세포의 모든 속력 분위수에서 콜라겐 농도 순서를 증명하고 두 세포의 인력과 척력이 균형을 이루는 유일한 거리를 구했다.

### 별도 수학 논증

균일한 x∈[0,1]에서 F의 할선 기울기는 0.07 이상이고 양 끝값은 0.06과 4.96이다. 따라서 속력의 u 분위수는 F(u)/μ이고 평균은 63/(40μ)다. 표 1의 μ=7.96,18.42,39.15에 대해 모두 엄격히 감소한다. 방향 갱신이 있는 경로의 순변위는 속력과 다르다.

R=8.4, A=1.25R, p=√7.2, q=√380이라 두자. 0<d<R에서 인력과 척력의 차는 양의 합과 p(1−d/A)−q(1−d/R)의 곱이다. 후자는 0에서 음수이고 R에서 양수인 일차식이다. 따라서 d*=RA(q−p)/(qA−pR)가 유일하다. 이보다 가까우면 밀고 멀면 끌어당긴다. R≤d<A에서는 인력만, d≥A에서는 둘 다 0이다. d=0의 방향은 별도 정의가 필요하다. 운동력이 없는 단독 쌍의 국소 안정성을 얻는다. 같은 점성에서 내부 힘은 중심 속도에서 상쇄되지만 상대속도에는 남는다. 시간 간격의 사건률 적분 x에 대해 1−exp(−x)=x−x²/2+O(x³)다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/CollagenSpheroidMotion.lean) · 운동력 다항식의 단조성, 점성에 따른 속력 순서, 쌍힘 상쇄와 평형의 일차식
- [수치·기호 검증 (SymPy)](../certificates/extracellular-matrix-density-regulates-nalpcbi1008764/verify.py) · 평균·이차 모멘트, 시간 이산화 잔차와 실제 계수에서의 유일근
- 원문 대조 · 식 (11)–(13)의 선형 확률은 작은 시간 간격 근사다. 구간 전체의 정확식으로 쓰지 않았다.
- 문제 분해 (로드맵) · 산소·증식·사멸과 무작위 방향 전환을 포함한 24시간 이동 및 7일 응집 분포의 동시 설명.
- [등록 질문](../problems/extracellular-matrix-density-regulates-nalpcbi1008764.json) · [가정과 증인](../lean/BioProblems/Statements/CollagenSpheroidMotion.lean) · [인증서](../certificates/extracellular-matrix-density-regulates-nalpcbi1008764/certificate.json)
- 원문 SHA-256 `62d3039de19591a15fd8d96cd7e2e7cf654af4ac7fad01ae4cafbeb8678eb4ba`

## 췌장 전구세포의 Dll1과 Jag1 결손 차이 · [jag1-notch-cis-interaction-4146702335963w](https://bioproblems.org/api/problems/jag1-notch-cis-interaction-4146702335963w)

**부분 해결** · [PMC9867774](https://pmc.ncbi.nlm.nih.gov/articles/PMC9867774/) · NIH iCite 20회 · Methods, cell interaction model and Eqs. (1)–(6), delayed Dll1 and Ptf1a variants

비음수 농도, 양의 반감 특성시간과 결합 상수에서 세포 내부와 이웃 결합, 두 리간드의 상이한 생성, 결손 조건과 시간 지연을 포함한 세포 운명 분리를 묻는다.

KX=(N−X)(D−X) | B(N,D)=ND/(N+D) | Gᴅ=aᴅK₃²/(K₃²+H²)+aʷP²/(P²+K₆²), Gⱼ=aⱼP²/(P²+K₄²)

**판정**  동일한 결합 규칙 아래에서도 두 리간드의 서로 다른 생성식 때문에 결손 효과가 달라질 조건을 도출했다.

### 별도 수학 논증

K>0이고 총량 N,D가 양수라면 잔차 (N−X)(D−X)−KX는 [0,min(N,D)]에서 엄격히 감소하고 양 끝의 부호가 다르다. 총량 하나가 0이면 X=0이다. S=N+D+K라 두면 근은 2ND/(S+√(S²−4ND))이고 X−ND/S=X²/S다. K가 0으로 가면 X는 min(N,D)로 간다. N=D=1에서 B는 1/2이므로 친화도만으로는 X를 근사할 수 없다. N=D=0에서는 B를 0으로 연속 확장한다.

B(N,D)−B(N,J)=N²(D−J)/((N+D)(N+J))다. 같은 결합 함수가 이 차이를 매개한다. P=0에서 H가 유한하고 aᴅ>0이면 Dll1만 생성되며 Jag1은 생성되지 않는다. Dll1 생성 두 계수 또는 Jag1 생성 계수를 끄면 해당 생성항은 사라지지만 초기 잔량은 소멸 시간을 거친다. 이 비대칭은 지연과 이웃 세포가 있는 공간 모형의 최종 분화율을 단독으로 결정하지 않는다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PancreaticCisCompetition.lean) · 물리적 근의 유일성, 근사 오차와 결합 순서, 같은 농도에서의 극한 반례
- [수치·기호 검증 (SymPy)](../certificates/jag1-notch-cis-interaction-4146702335963w/verify.py) · 정확근 대입, 포화와 농도비 극한, 곡률과 리간드 합성 차
- 원문 대조 · 수용체 과잉을 전제한 결합 근사는 명시된 근사다. 강한 결합만으로 정당화되지 않는다.
- 문제 분해 (로드맵) · 이웃 신호와 지연을 반영한 장시간 세포 운명 분리 및 결손 표현형 비교.
- [등록 질문](../problems/jag1-notch-cis-interaction-4146702335963w.json) · [가정과 증인](../lean/BioProblems/Statements/PancreaticCisCompetition.lean) · [인증서](../certificates/jag1-notch-cis-interaction-4146702335963w/certificate.json)
- 원문 SHA-256 `6394e7b8e5044f912ec8b556830c16c7d75c7eb936c0ab43086545c5e6eacdea`

## 세포 주기와 고형암 침윤 전선의 이동 · [cellular-energy-cycle-mediates-2advs202400719](https://bioproblems.org/api/problems/cellular-energy-cycle-mediates-2advs202400719)

**부분 해결** · [PMC11348062](https://pmc.ncbi.nlm.nih.gov/articles/PMC11348062/) · NIH iCite 4회 · Eqs. (1)–(16), Methods, refractory period and passive transport

다섯 주기의 정규화된 밀도, 공간 이동, 끝점 무유속과 먼 쪽 기울기 조건, G2 불응기 및 M기 유입의 보존, 3차원 침윤에서의 집단 흐름을 구분한다.

G2 inflow = eG₂ ρₛ | p=exp(−bτ) | h=bm/((b+m)p−m) | ΔJ=ρG₂(1−ρG₂)r

**판정**  식 (3)의 G2기 유입 오식을 반례로 확인하고, 보존을 회복하는 유일한 유입항과 불응기가 허용되는 범위를 증명했다.

### 별도 수학 논증

G0,G1,S,G2,M 분율을 순서대로 (0.2,0.3,0.1,0.2,0.2), eG₂=2로 둔다. 식 (3)을 합하면 모세포 분열로 기대되는 순증가 외에 eG₂(ρG₁−ρₛ)=0.4가 남는다. S기 유출을 G2기로 넘기면 모든 내부 전이가 상쇄된다. 다른 항이 고정되고 eG₂>0이면 이 보정은 유일하다. 같은 확산계수와 Σρᵢ=1에서 총 확산항은 0이다. 좌측 무유속을 사용하면 V+ΣρᵢVᵢ는 0에서 x까지 eG₀ρᴍ+c의 적분이다. 먼 쪽의 농도 기울기 0은 이 적분을 0으로 강제하지 않는다. G2 분율 u의 추가 속도 r<0가 유발하는 상대 유량 u(1−u)r은 내부에서 음수이며 양 끝에서 사라진다.

정상 연령밀도는 단위 유입당 τ 이전에 exp(−ba), 이후에 p exp(−(b+h)(a−τ))다. 두 구간 질량은 (1−p)/b, p/(b+h)다. 둘째 질량에 h를 곱한 값을 전체 질량의 m배와 같게 놓으면 식 (16)을 얻는다. b,m>0일 때 0≤τ<log(1+b/m)/b에서만 양의 유한 해가 있다. 경계에서는 무한대로 발산하고 그 이후에는 양의 해가 없다. τ=0이면 h=m이다. b=0은 직접 질량 τ와 1/h로 계산하여 τ<1/m일 때 h=m/(1−mτ)다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/InvasiveCycleTransit.lean) · 인쇄식 반례, 주기 보존과 유일 보정, 유입·유출 균형, 수송 상쇄와 방향
- [수치·기호 검증 (SymPy)](../certificates/cellular-energy-cycle-mediates-2advs202400719/verify.py) · 두 연령 구간 적분, 유량 보존, 지연 한계와 영희석 극한
- 원문 대조 · 식 (3) G2기 유입의 ρG₁을 ρₛ로 교체해야 식 (4) 및 (5)–(6)의 진행 순서와 맞는다.
- 문제 분해 (로드맵) · 보정한 공간 모형의 시간별 해와 3차원 집단 침윤 패턴의 정량적 연결.
- [등록 질문](../problems/cellular-energy-cycle-mediates-2advs202400719.json) · [가정과 증인](../lean/BioProblems/Statements/InvasiveCycleTransit.lean) · [인증서](../certificates/cellular-energy-cycle-mediates-2advs202400719/certificate.json)
- 원문 SHA-256 `5e6fa8989390d6aca45c08dc6ebde075863e7e6a7cfcfd4104637338ce7159ca`

## 면역세포 약물 병용과 새로운 발현 상태 · [therapeutic-algebra-immunomodulatory-drug-re-220810661](https://bioproblems.org/api/problems/therapeutic-algebra-immunomodulatory-drug-re-220810661)

**부분 해결** · [2208.10661](https://arxiv.org/abs/2208.10661) · OpenAlex 2회 · D-SPIN energy and normalized law, Figs. 2, drug combinations and dose titration sections

같은 조절망과 상태 공간에서 골수계·림프계의 단독·병용 반응, 가산 및 비가산 입력과 새 세포 상태의 분포, 실제 세포군 및 농도별 비교가 목표다.

Pₕ(s)=exp(−Eₕ(s))/Zₕ | Eₕ=−ΣJᵢⱼsᵢsⱼ−Σhᵢsᵢ | Pₐᵦ ∝ PₐPᵦ/P₀

**판정**  단독 약물 분포로 병용 분포를 정확히 복원할 수 있는 조건과 새 최빈 상태의 출현을 보였다.

### 별도 수학 논증

공통 유한 상태 집합에서 J를 고정한다. 입력이 h에서 h+a와 h+b로 달라질 때 각각의 확률은 기저 분포에 exp(a·s), exp(b·s)를 곱한 뒤 정규화한 값이다. 따라서 가산 병용은 PₐPᵦ/P₀를 그 합으로 나눈 분포다. 추가 입력 Δ가 있다면 각 s,t의 확률비에 exp(Δ·(s−t))가 곱해진다. 모든 비가 그대로일 필요충분조건은 Δ가 상태 차의 선형생성공간에 수직인 것이다. 이는 정규화 상수에 감춰지는 입력까지 고려한다.

예를 들어 세 단위벡터 상태, 균일한 기저와 가중치 (4,1,3), (1,4,3)를 택한다. 각 좌표 로그를 입력으로 쓰면 실현된다. 두 단독 조건의 최빈 상태는 각각 첫째와 둘째다. 병용 가중치 (4,4,9)의 셋째 확률은 9/17이고 유일하게 가장 크다. 셋째 가중치에 1/3을 더 곱하면 이 순위가 사라진다. 이 예는 원리의 증인이며 관측 빈도는 아니다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ImmuneResponseSuperposition.lean) · 상태 쌍의 비율과 순위 조건, 새로운 최빈 상태, 추가 가중치의 식별 조건
- [수치·기호 검증 (SymPy)](../certificates/therapeutic-algebra-immunomodulatory-drug-re-220810661/verify.py) · 정규화 전후의 비율, 비가산 항의 로그 효과와 최빈 상태 전환
- 원문 대조 · 유한 에너지에서는 모든 허용 상태의 확률이 양수다. 새 상태의 출현은 기존 확률 0이 양수가 되는 현상과 다르다.
- 문제 분해 (로드맵) · 실제 골수계·림프계 세포와 농도별 병용 분포에서 공통 조절망의 정량 적합성.
- [등록 질문](../problems/therapeutic-algebra-immunomodulatory-drug-re-220810661.json) · [가정과 증인](../lean/BioProblems/Statements/ImmuneResponseSuperposition.lean) · [인증서](../certificates/therapeutic-algebra-immunomodulatory-drug-re-220810661/certificate.json)
- 원문 SHA-256 `38e01b9df6018c5c05291a56afdc51c42c7cca181dc5a5b4afd54f22b2ff86b1`

## 줄기세포 유래 신장 세관의 나트륨 수송 · [sodium-transport-kidney-tubuloids-pilot-nalpcbi1015002](https://bioproblems.org/api/problems/sodium-transport-kidney-tubuloids-pilot-nalpcbi1015002)

**부분 해결** · [PMC13838197](https://pmc.ncbi.nlm.nih.gov/articles/PMC13838197/) · OpenAlex 0회 · Methods (2.1)–(2.4), Table 1, individual transporter fluxes

원문의 세 구획, 여러 세관 분절과 막전위, 대조·억제·저삼투 환경을 유지한다. 합산 농도와 수송체별 기여도를 구분해 개별 기여도를 재구성하는 문제다.

I=kx(A−B exp(−x))/(1−exp(−x)) | x=zFΔV/(RT) | A₁+A₂+A₃=2s+E

**판정**  합계만으로 개별 수송을 정할 수 없는 이유와 이상화된 억제 실험에서 유일하게 복원되는 조건을 도출했다.

### 별도 수학 논증

식 (2.2)에서 전압차를 무차원화한 x의 0 근방 전개는 k(A−B)+kx(A+B)/2+O(x²)다. 양의 A,B,k에서 전류가 사라지는 지점은 x=log(B/A)이며 같은 농도에서는 0이다. 수송 두 항을 X+h, Y−h로 바꾸면 총량은 변하지 않는다. 양의 항에서도 0<h<Y가 가능하다.

표 2의 공통 펌프 억제 조건에서 나머지 배경 d가 고정되고 NKCC2, NCC, ENaC의 유량 Xᵢ 자체가 억제 후 일정 비율 r로 바뀐다고 가정한 비교 모형을 따로 보자. s=d+ΣXᵢ, Aᵢ=s−(1−r)Xᵢ, E=d+rΣXᵢ다. r≠1이면 Xᵢ=(s−Aᵢ)/(1−r)와 d=s−ΣXᵢ가 유일하며 ΣAᵢ=2s+E이면 모든 관측을 재현한다. 비음수 제약이 있으면 복원값의 부호도 검사해야 한다. r=1에서는 모든 총합이 같아야 하며 분해가 식별되지 않는다. 실제 모형은 식 (2.1)과 (2.4)의 물질수지에 따라 농도도 변하므로 표의 0.1을 유량비로 단정할 수 없다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TubuloidSodiumFlux.lean) · 합계의 비유일성, 억제 대비식과 복원, 전기화학 평형 조건
- [수치·기호 검증 (SymPy)](../certificates/sodium-transport-kidney-tubuloids-pilot-nalpcbi1015002/verify.py) · 영전압 극한·기울기, 양쪽 교환, 설계행렬 계수와 일관성
- 원문 대조 · 식 (2.2)의 0/0은 제거 가능한 특이점이다. 표 2의 발현량 계수는 유량에 직접 곱하는 상수가 아니다.
- 문제 분해 (로드맵) · 막전위와 농도 재평형을 포함한 실제 세관 분절별 기여도 및 매개변수 식별.
- [등록 질문](../problems/sodium-transport-kidney-tubuloids-pilot-nalpcbi1015002.json) · [가정과 증인](../lean/BioProblems/Statements/TubuloidSodiumFlux.lean) · [인증서](../certificates/sodium-transport-kidney-tubuloids-pilot-nalpcbi1015002/certificate.json)
- 원문 SHA-256 `951e145fa20b4eec352b337ca91ab4f098dd6a5bcb1614096da10067f18c54b9`

## 식물 정단 줄기세포의 분열축과 대칭 · [3d-mechano-geometric-multicellular-apical-260513070](https://bioproblems.org/api/problems/3d-mechano-geometric-multicellular-apical-260513070)

**부분 해결** · [2605.13070](https://arxiv.org/abs/2605.13070) · OpenAlex 0회 · 2_model.tex, Cell wall growth, bozorg remeshing, least area and maxtension

3차원 삼각망, 팽압·탄성·비가역 성장과 재격자화, 180×180 후보에서 최소 면적과 최대 장력 규칙, 동률과 대칭 형성 과정을 유지한다.

L′=L+ΔtΦ max(l−(1+ε)L,0) | S(d)=Σ areaᵢ(σ₁ᵢ−σ₂ᵢ)|d·pᵢ|

**판정**  성장 갱신의 임계 간격을 구하고 최대 장력 규칙이 서로 직교하는 분열축을 동시에 선택할 수 있음을 증명했다.

### 별도 수학 논증

l과 ε≥0을 고정하고 y=ΔtΦ>0라 하자. L<l/(1+ε)이면 목표와의 차에 1−y(1+ε)가 곱해진다. y(1+ε)<1이면 아래에서 기하급수적으로 접근하고 같으면 한 번에 도달한다. 크면 초과한 뒤 고정 하중에서는 더 자라지 않는다. 재격자화의 l′√Σ(1−2λᵢ)|t·sᵢ|²는 양의 주신장에 대응하는 Euler–Almansi 변형률이면 실수이고 등방일 때 방향에 무관하다.

장력 차에 면적을 곱한 가중치가 같고 두 방향이 x,y축인 국소 점수 예를 택한다. 단위벡터 (x,y,z)에 대해 (|x|+|y|)²=2(1−z²)−(|x|−|y|)²다. 따라서 180×180 격자의 θ=90°, φ=45°와 135°가 모두 최적이고 서로 직교한다. 모든 면이 등방이면 모든 방향이 동률이다. 점수 오차가 각각 e 이하일 때 2e를 넘는 격차는 보존된다. 대칭 보존의 귀납에는 격자·초기망·힘·동률 처리·재격자화가 모두 해당 대칭과 가환해야 한다. 이 국소 예만으로 비대칭 초기 조직에서의 전신 대칭 형성 여부는 판정할 수 없다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ApicalDivisionGeometry.lean) · 성장 개시, 초과량, 장력 점수 상한과 동률, 오차에 강한 순위 조건
- [수치·기호 검증 (SymPy)](../certificates/3d-mechano-geometric-multicellular-apical-260513070/verify.py) · 변형률 등방성, 반대 방향 불변성, 격자 동률의 정확한 값
- 원문 대조 · 방향과 역방향이 같은 평면을 나타내는 중복을 제외하고도 동률이 남는다. 확인된 식 자체의 오식은 없다.
- 문제 분해 (로드맵) · 팽압·최소 면적·재격자화와 실제 동률 선택을 포함한 반복 분열의 대칭 형성.
- [등록 질문](../problems/3d-mechano-geometric-multicellular-apical-260513070.json) · [가정과 증인](../lean/BioProblems/Statements/ApicalDivisionGeometry.lean) · [인증서](../certificates/3d-mechano-geometric-multicellular-apical-260513070/certificate.json)
- 원문 SHA-256 `48419b4a4fb9d221de8297c2b124cb7051f20aa7267ada496a1c341e0c417dcc`
