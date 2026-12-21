# BioProblems Track B 66 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 대장암 세포사멸 모형에서 AKT와 결합체를 합한 총량의 변화 · [mathematical-modeling-highlights-compl-jisci201901015](https://bioproblems.org/api/problems/mathematical-modeling-highlights-compl-jisci201901015)

**부분 해결** · [원문](https://doi.org/10.1016/j.isci.2019.01.015) · PMC6354781, supplemental Tables S3–S4, reactions 6, 7, 17, 18 and species 9, 13, 15–17, 23, 31, 33, 34, 36 · 인용 17 · RCR 0.62

**등록 수리 명제**  We investigated the dynamic interactions between AKT and key apoptotic proteins and constructed a deterministic ordinary differential equation protein interaction model of extrinsic apoptosis.

**등록 질문**  Although it is known to regulate several proteins in the apoptotic pathway, its system-level effects remain poorly understood.

**고정한 식**  S=x₁₅+x₁₆+x₁₇+x₂₃+x₃₃+x₃₄+x₃₆ | S′=s₁₅−Σrᵢxᵢ+(k₁₈−kc₁₈)x₃₆

보충표의 7개 AKT 보유 상태를 합하면 내부 반응에서 상쇄돼야 하는 항이 남는다. 반응표대로 수정한 뒤 총량의 상하한을 구했다.

**형식증명 (Lean 4)**  7개 반응식 내부 유량 합, 복합체가 양수일 때 상쇄 필요충분조건, 표의 상수 반례와 SMAC 전환 첨자의 반례·보정. [명제](../lean/BioProblems/Statements/AktSuppBalance.lean) · [증명](../lean/BioProblems/Proofs/AktSuppBalance.lean)

**수치·기호 검증 (SymPy)**  7개 식의 합과 보정 후 잔차, 같은 분해율에서 총량의 시간해를 검사했다. [검증 코드](../certificates/mathematical-modeling-highlights-compl-jisci201901015/verify.py) · [인증서](../certificates/mathematical-modeling-highlights-compl-jisci201901015/certificate.json)

**별도 수학 논증**

S3의 결합·해리 순유량 10,11,14,15,17,18을 u,v,w,x,y,z로, 촉매반응 10,17을 j,k로 두자. S4의 합성·분해 이외의 변화량은 순서대로 j−w+k+k₁₈x₃₆, −u−v+w−x−y−z, v, x, u−j, y−k, z−kc₁₈x₃₆이다. 합하면 표시한 잔차가 남는다. 15행의 복합체 해소항을 kc₁₈x₃₆으로 고치면 S′=s₁₅−Σrᵢxᵢ이다. 모든 성분이 음이 아니고 분해율 최솟값과 최댓값이 l,h라면 B(h,t)≤S(t)≤B(l,t)이다. 여기서 B(r,t)=S(0)exp(−rt)+s₁₅(1−exp(−rt))/r이고 B(0,t)=S(0)+s₁₅t이다. 상미분 부등식에 적분 인자를 곱하면 얻는다. l=h이면 등식이므로 결합 재분배만 바꿔서는 총량의 시간 경로를 바꿀 수 없다. 보충자료 PDF SHA-256 53f52bc9336b97228e9d09a247469177b8f806d50198a86668bd9848a855ed27.

**오식 감사**  S4의 15행에 k₁₈=10⁻⁹가 쓰였으나 S3와 36행에서는 kc₁₈=1이다. x₃₆=1에서 잔차는 10⁻⁹−1이다. 9·31행의 x₃₁ 전환 첨자 6도 반응 7과 맞춰 7로 쓰면 13행과 상쇄된다. 예컨대 두 촉매율이 1과 2이면 잔차가 생기지만 해당 표의 두 값은 같아 이 첨자 차이는 수치상 사라진다.

**문제 분해 (로드맵)**  세포사멸 지표까지 연결되는 전체 동역학 및 신호별 효과는 남는다. 인쇄된 식으로 실제 구현의 오류까지 단정할 수 없다.

원문 파일 SHA-256  `3ecb33a6d25cc2b48780b337e165b5507826d50bcdf728376b50bacef2db3393`

## 전립선암의 두 세포 집단에서 치료 순서와 최종 구성비의 관계 · [standing-variations-modeling-captures-ancers13081872](https://bioproblems.org/api/problems/standing-variations-modeling-captures-ancers13081872)

**부분 해결** · [원문](https://doi.org/10.3390/cancers13081872) · PMC8070719, Supplement S1.1, Eqs. S1.1–S1.2, shared CTL killing term · 인용 11 · RCR 0.61

**등록 수리 명제**  However, survival benefit is modest and the optimal combination or schedule of sipuleucel-T with androgen depletion remains unknown.

**등록 질문**  However, survival benefit is modest and the optimal combination or schedule of sipuleucel-T with androgen depletion remains unknown.

**고정한 식**  N′=(r−h)N, M′=(s−h)M | (log(M/N))′=s−r | p′=p(1−p)(s−r)

공통 면역 사멸항은 두 종양 집단의 구성비에서 소거된다. 진료 일정의 효과 중 어느 부분이 구성비만으로 식별되지 않는지 밝혔다.

**형식증명 (Lean 4)**  공통항 소거와 비율 방정식, 최종 비율 조건의 동치, 두 상태의 노출시간에 따른 단조성. [명제](../lean/BioProblems/Statements/ProstateLogOdds.lean) · [증명](../lean/BioProblems/Proofs/ProstateLogOdds.lean)

**수치·기호 검증 (SymPy)**  몫의 미분, 일정 교환, 누적 공통 위험에 따른 전체량 미분, 전환 기울기를 검사했다. [검증 코드](../certificates/standing-variations-modeling-captures-ancers13081872/verify.py) · [인증서](../certificates/standing-variations-modeling-captures-ancers13081872/certificate.json)

**별도 수학 논증**

보충 식의 증식률에 해당 시기의 계수를 곱하고 세 종류의 비면역 사멸률을 뺀 순성장률을 감수성 N에는 r, 저항성 M에는 s로 쓴다. 두 식에 동일한 세포독성 T세포 매개 사멸률 h가 포함된다. 이 항은 다른 상태에 의존해도 된다. 해 구간에서 R=∫r, S=∫s, H=∫h로 놓으면 총량은 exp(−H)(N₀exp R+M₀exp S)이다. 저항성 비율이 y 이상일 조건은 (1−y)M₀exp S≥yN₀exp R이다. 한 집단만 있으면 비율은 0 또는 1로 고정되고 양쪽이 모두 없으면 정의되지 않는다. 둘 다 양수이면 로그 오즈의 증분은 S−R이다. 기간 T 중 두 상태에 대해 s−r가 각각 a,b로 일정하고 두 번째 상태의 지속시간이 u이면 증분은 Ta+u(b−a)이다. 같은 u에서 순서는 무관하고, u에 대한 단조성은 b−a의 부호로 결정된다. R,S가 같은 두 경로의 최종 총량 비교는 H 비교로 완전히 환원되지만 H는 순서에 따라 달라질 수 있다. 보충자료 PDF SHA-256 941db151d9a192435bbca06b3f07ab167fc3e542c6b1ecb826c9f4609e085990.

**오식 감사**  보충 식 S1.1–S1.2의 공통항 동일성을 대조했다. 구성비 불변성을 전체 종양량 불변성으로 확대할 수 없다.

**문제 분해 (로드맵)**  원래의 연동계에서 누적 면역 효과와 생존 목표까지 고려한 전역 최적 일정이 남는다.

원문 파일 SHA-256  `d0bcf81f480d93a7d1f0ef77e39833a10dcc925996923cdaf52e4232ef1c0cee`

## 간암 문맥 종양혈전 모형에서 특정 경로와 충돌 확률의 차이 · [collision-probability-model-portal-nalpone0130366](https://bioproblems.org/api/problems/collision-probability-model-portal-nalpone0130366)

**부분 해결** · [원문](https://doi.org/10.1371/journal.pone.0130366) · PMC4489575, Eqs. 12–13, 15–22, 25–29, random walks · 인용 5 · RCR 0.23

**등록 수리 명제**  Some promising results have been achieved for venous metastases of hepatocellular carcinoma; however, the etiology of PVTT is largely unknown, and it is unclear why the incidence of PVTT is not proportional to its distance from the carcinoma.

**등록 질문**  Some promising results have been achieved for venous metastases of hepatocellular carcinoma; however, the etiology of PVTT is largely unknown, and it is unclear why the incidence of PVTT is not proportional to its distance from the carcinoma.

**고정한 식**  q=1/(360k) | P(path)=qⁿ | P(event)=Nₙqⁿ (equiprobable disjoint paths)

식 22의 부등호가 뒤집혀 있다. 같은 길이의 모든 충돌 경로를 합산하면 경로 수에 따라 비교 방향이 다시 달라진다.

**형식증명 (Lean 4)**  임의의 허용 지수에 대한 올바른 부등호, 정수 예시 반례, 경로 수 비교 동치, 원점 표기와 삼각함수 미분·길이 보정. [명제](../lean/BioProblems/Statements/PortalPathCount.lean) · [증명](../lean/BioProblems/Proofs/PortalPathCount.lean)

**수치·기호 검증 (SymPy)**  1/360 반례, 두 경로의 합, 최초 도달 예시, 10단계까지 반사 원리의 계수 항등식과 미분값. [검증 코드](../certificates/collision-probability-model-portal-nalpone0130366/verify.py) · [인증서](../certificates/collision-probability-model-portal-nalpone0130366/certificate.json)

**별도 수학 논증**

균일하게 가능한 방향 수 360k가 2 이상의 정수일 때 0<q<1이다. 지정한 경로 하나라면 0<m<n에서 qⁿ<qⁿ⁻ᵐ이다. m=0 또는 q=1이면 같다. 도달 사건 전체에 대해서는 길이 n과 n−m의 서로소 경로 수를 A,B라 할 때 Aqⁿ>Bqⁿ⁻ᵐ과 Aqᵐ>B가 동치다. 독립인 것은 변위이며 위치는 그 누적합이다. 예컨대 두 방향의 대칭 보행은 두 걸음 뒤 원점으로 가는 두 경로를 합쳐 확률 1/2이다. 이 보행에서 거리 d>0에 n걸음 만에 처음 도착할 확률은 n≥d이고 n−d가 짝수일 때 (d/n)C(n,(n+d)/2)2⁻ⁿ, 그 외에는 0이다. 마지막 걸음을 빼고 그 전에 d에 닿은 경로를 첫 접촉 이후 반사하면 C(n−1,j−1)−C(n−1,j)가 남는다. j=(n+d)/2이다. 거리 1에 3걸음까지 닿을 확률은 5/8이다. 실제 혈관에 이 일차원 예시를 대입한 것은 아니다.

**오식 감사**  식 22에서 k=1,n=2,m=1이면 1/360²<1/360이다. 식 17·20 좌변은 Wₙ과 Wₙ₋ₘ이어야 한다. 식 12 뒤의 cos 미분은 −sin이다. 길이가 d/sin θ이면 θ=π에서 정의되지 않고 0<θ<π 중 π/2에서 최소이다.

**문제 분해 (로드맵)**  실제 혈류의 경계, 농도와 충돌 경로 수를 함께 정해야 병변 거리와 발생률의 관계를 결론 내릴 수 있다.

원문 파일 SHA-256  `30557c0ed5ae76aa3b50fdadcd45587ed8f1e419ee3980848d32eead6aeb53a4`

## 배아줄기세포가 서로 다르게 모여도 같은 패턴 점수를 받는 조건 · [predicting-pattern-formation-embryonic-41598020732284](https://bioproblems.org/api/problems/predicting-pattern-formation-embryonic-41598020732284)

**부분 해결** · [원문](https://doi.org/10.1038/s41598-020-73228-4) · PMC7529768, Eqs. 1–4, Figs. 4 and 6, T+ and T− pattern distances · 인용 3 · RCR 0.13

**등록 수리 명제**  The mechanisms of pattern formation during embryonic development remain poorly understood.

**등록 질문**  The mechanisms of pattern formation during embryonic development remain poorly understood.

**고정한 식**  F∝1/D² | vactual=vΣF/Σ‖F‖ | T=(max g+min g)/2 | SCAPD=|E₊−M₊|+|E₋−M₋|

두 세포 유형의 영역별 총량만 유지하면 서로 다른 밀도 지도가 같은 점수를 받는다. 거리가 0인 패턴의 조건을 정확히 구했다.

**형식증명 (Lean 4)**  두 총량이 일치할 필요충분조건, 구역 내부의 질량 재배치, 양의 일차변환에서 경계 보존과 두 힘의 합 상한. [명제](../lean/BioProblems/Statements/EmbryoPatternKernel.lean) · [증명](../lean/BioProblems/Proofs/EmbryoPatternKernel.lean)

**수치·기호 검증 (SymPy)**  네 구획의 선형 사상 영공간, 서로 다른 분포가 같은 관측을 주는 예와 힘·문턱 항등식을 검산했다. [검증 코드](../certificates/predicting-pattern-formation-embryonic-41598020732284/verify.py) · [인증서](../certificates/predicting-pattern-formation-embryonic-41598020732284/certificate.json)

**별도 수학 논증**

원문의 실험 자료로 고정된 두 고밀도 영역에서 각각 적분한 값만 점수에 들어간다. 각 영역 안에 양의 면적을 가진 두 조각을 잡고 같은 양을 한쪽에서 다른 쪽으로 옮기면 두 적분과 전체 밀도는 그대로다. 이동량은 원래 질량 이하로 제한한다. 역으로 점수 0이면 두 절댓값이 모두 0이다. 따라서 정규화된 밀도장에서도 점수가 구별하는 대상은 두 적분의 순서쌍이다. 양의 기울기의 일차변환은 최대·최소의 중점을 같은 방식으로 옮겨 문턱을 넘는 지점을 보존한다. 식 2에서 유한하고 0이 아닌 힘들이 있으면 삼각부등식으로 속력은 v 이하이다. 모두 같은 방향일 때 상한에 닿고 대칭인 두 반대 힘은 정지한다. 모든 힘이 0이면 별도 규칙이 필요하다.

**오식 감사**  점수식은 두 차이의 절댓값을 각각 취한다. 밀도 지도의 동일성까지 보장하지 않는다. 인쇄식 자체의 오식은 확인되지 않았다.

**문제 분해 (로드맵)**  실제 허용된 모형 궤적 중 어느 상호작용이 패턴을 생성했는지와 개별 기전의 판별이 남는다.

원문 파일 SHA-256  `89999489458dcd22cd5af13c30a78ec9a3dae4f7014a820a9fab5aa34b6cc279`

## 구형 종양의 성장이 멈출 때 외부 압력과 표면 변형의 관계 · [chemomechanical-regulation-growing-tis-pmid39679269](https://bioproblems.org/api/problems/chemomechanical-regulation-growing-tis-pmid39679269)

**부분 해결** · [원문](https://pubmed.ncbi.nlm.nih.gov/39679269/) · PMC11643224, Eq. 15, Fig. 8 and Eqs. 63–66, incompressible β=0 · 인용 0 · RCR 0.00

**등록 수리 명제**  However, it is still not well understood how complex patterns of tissue growth emerge.

**등록 질문**  However, it is still not well understood how complex patterns of tissue growth emerge.

**고정한 식**  q=fₑθ(R)² | G(q)=(q⁻²+2q−3)/2+(2/3)(q⁻²−q) | Fext=k/2−G(q)

비압축성 구형 평형에서 논문의 수치적 변형 범위를 가정하면 가능한 표면 변형은 하중마다 하나뿐이다. 압력은 0보다 크고 k/2 이하여야 한다.

**형식증명 (Lean 4)**  제곱 변형률에 대한 손실의 엄격한 감소, 경계·중심 조건을 함께 썼을 때의 하중 범위와 상한 등호 조건. [명제](../lean/BioProblems/Statements/TumorElasticLoad.lean) · [증명](../lean/BioProblems/Proofs/TumorElasticLoad.lean)

**수치·기호 검증 (SymPy)**  변형 에너지와 응력차를 합친 유리함수의 인수분해, 미분과 두 입력의 차, 변형값 두 사례. [검증 코드](../certificates/chemomechanical-regulation-growing-tis-pmid39679269/verify.py) · [인증서](../certificates/chemomechanical-regulation-growing-tis-pmid39679269/certificate.json)

**별도 수학 논증**

β=0, 무차원 전단계수 1, 구형 3차원, k>0이며 원문 그림 8의 수치적 관찰 0<fₑθ≤1을 조건으로 둔다. 비압축성에서 반경 방향 신장률은 1/q이므로 식 15와 식 65를 결합하면 표시한 G이다. G(1)=0, G(0+)=∞이고 G′(q)=(q³−7)/(3q³)<0이다. 따라서 표면 방정식만 보면 F≤k/2 각각에 대해 해가 유일하다. 식 66의 적분은 R에서 0까지의 방향이므로 부호를 바꾸면 F=k c(R,0)²/2+∫₀ᴿ(2/s)(fₑθ⁻⁴−fₑθ²)ds이다. 중심 농도가 양수이고 정칙이면 F>0이다. F=k/2인 경우와 표면 q=1은 동치다. 식 42의 겔 하중은 R₀,cH>0일 때 R에 대해 엄격히 증가하고 R₀에서 0이므로 이 경우 유한 양의 평형은 R>R₀여야 한다.

**오식 감사**  식 66의 역방향 적분 부호를 대조했다. 응력과 에너지의 합에 괄호가 있는 식 65와 양립한다. 평형 부재만으로 수축 또는 발산의 시간 극한은 따라오지 않는다.

**문제 분해 (로드맵)**  0<fₑθ≤1의 전역 보장, 내부 경계값 문제의 존재·유일성과 시간에 따른 패턴 형성이 남는다.

원문 파일 SHA-256  `46b7c8add7c577a40f2f60b45f136e73dd24c29a81358378f77de4c81f0df489`

## 다발성 유방암 세포 이동에서 과거 마찰을 즉시 마찰로 근사할 수 있는 조건 · [invasion-dynamics-multifocal-breast-6jbpj202606017](https://bioproblems.org/api/problems/invasion-dynamics-multifocal-breast-6jbpj202606017)

**부분 해결** · [원문](https://doi.org/10.1016/j.bpj.2026.06.017) · PMC13394874, Eqs. 1–4, generalized Langevin equation and effective friction · 인용 0 · RCR 미제공

**등록 수리 명제**  Breast cancer in human patients often occurs as multifocal lesions, and the mechanisms through which primary tumors in proximity interact with each other is not well understood.

**등록 질문**  Breast cancer in human patients often occurs as multifocal lesions, and the mechanisms through which primary tumors in proximity interact with each other is not well understood.

**고정한 식**  Γ(t)=γ₀+Σγⱼ exp(−t/τⱼ) | Γeff=γ₀+Σγⱼτⱼ | Fmech=κA∂xA+κs∂xs

식 2의 상수항을 그대로 적분하면 식 4의 순간 마찰로 환원되지 않는다. 순간항을 분리하고 과거 속도를 현재 값으로 바꿀 때의 오차 상한을 구했다.

**형식증명 (Lean 4)**  상수항 반례와 일치 조건, 순간항을 쓴 유효 마찰, 두 오차의 결합 부등식, 기공 크기에 따른 마찰 순서와 이동 기여의 부호. [명제](../lean/BioProblems/Statements/BreastMemoryKernel.lean) · [증명](../lean/BioProblems/Proofs/BreastMemoryKernel.lean)

**수치·기호 검증 (SymPy)**  상수항과 지수 커널의 적분, 첫 모멘트와 일차 속도에서 오차 경계의 달성 여부를 계산했다. [검증 코드](../certificates/invasion-dynamics-multifocal-breast-6jbpj202606017/verify.py) · [인증서](../certificates/invasion-dynamics-multifocal-breast-6jbpj202606017/certificate.json)

**별도 수학 논증**

식 1에 식 2를 대입하면 γ₀의 기여는 γ₀(x(t)−x(0))이다. 순간 마찰을 의도하면 γ₀v(t)를 적분 밖에 두어야 한다. 남은 각 항에 대해 wⱼ(t)=γⱼ(A(t),s(t))v(t)가 과거 구간에서 Lipschitz 상수 Lⱼ를 갖고 τⱼ>0이 일정하다고 하자. ∫₀ᵗexp(−u/τⱼ)wⱼ(t−u)du에서 τⱼwⱼ(t)를 빼고 절댓값을 취하면 τⱼexp(−t/τⱼ)|wⱼ(t)|+Lⱼτⱼ²[1−(1+t/τⱼ)exp(−t/τⱼ)] 이하이다. 첫 항은 적분하지 않은 꼬리이고 두 번째는 u exp(−u/τⱼ)를 적분한 값이다. wⱼ(t)≥0이며 wⱼ(t−u)=wⱼ(t)−Lⱼu이면 등호가 성립한다. 두 항의 오차를 더하면 된다. 유효 마찰이 양수이면 힘 잔차를 그 값으로 나눠 국소 속도 오차를 얻는다.

**오식 감사**  γ₀=v=1,t=2에서 상수 적분은 2, 순간값은 1이다. 식 9 앞의 두 번째 ∂xA>0은 기공 감소를 나타내려면 ∂xs<0이어야 한다. ∂xA=1, ∂xs=1은 반례다. 기공이 커질수록 마찰이 감소한다는 가정에서는 작은 기공 쪽 마찰이 더 크다.

**문제 분해 (로드맵)**  두 종양 사이의 비균질 신호장과 확률적 이동이 실제 침윤을 설명하는 범위가 남는다.

원문 파일 SHA-256  `79e7ef7480040331741eccd6fcf1861ce4eea1e9e1354526405994bb41d00be1`

