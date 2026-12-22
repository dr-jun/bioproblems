# Track B 제102차 수학 검증

기존 질문과 수학적 범위를 보존했다. 상태는 원문 모형에 대한 판정이다. 임상 효과나 치료 권고로 확대할 수 없다. 기존 결과의 독립 재검증과 추가 분석이며 저자가 남긴 추측의 최초 풀이로 집계하지 않는다.

## 종양을 유발하는 유전자 집합의 구별 · [simultaneous-identification-multiple-d-nalpcbi1003054](https://bioproblems.org/api/problems/simultaneous-identification-multiple-d-nalpcbi1003054)

**부분 해결** · [PMC3662702](https://pmc.ncbi.nlm.nih.gov/articles/PMC3662702/) · Europe PMC 173회 · Multi-Dendrix (1)–(7), disjoint gene sets and permutation distance

환자 m명, 유전자 n개, t개 경로의 크기 제약을 지키며 포괄성과 상호 배타성을 최대화한다. 최적 경로의 결정과 실제 발암 원인의 식별을 구분한다.

W(M)=2·card Γ(M)−Σ card Γ(g) | hᵢ=Σ AᵢⱼIⱼ | Wᵢ=2Cᵢ−hᵢ | Σρ Iρ(j)≤1, j=1,…,n

**판정**  출판 정수계획의 유전자 범위가 잘못되어 경로 중복이 허용된다. 반례의 최댓값은 2에서 1로 내려간다. 올바른 최적해의 구성과 동률 식별 한계를 밝혔다.

### 별도 수학 논증

환자 i가 경로 안에서 h개 변이를 갖는다고 하자. 식 (5c)에서 C≤h이고 C는 이진이다. 목적함수의 계수가 2라서 h=0일 때는 0만 가능하고, h>0이면 1이 유일한 최대화 선택이다. 따라서 각 행의 점수는 0,1,0,−1,…이고 이미 맞힌 환자에 변이를 하나 더 더하면 점수가 1 감소한다. 이 논증은 식 (2)의 단위 중복 벌점에 해당한다. 중복에 비음수 가중치 β를 주면 첫 적중은 +1, 뒤의 증분은 −β이며 포괄 지시변수 계수는 1+β다.

**정수계획 반례.** m=1, n=3, t=2, 크기 1∼2, A=(0,1,0)으로 놓는다. 식 (7c)의 범위를 문자 그대로 쓰면 경로 {2}, {2,3}은 첫 유전자만 검사하므로 가능하고 점수는 2다. 행당 상한 1이므로 최적이다. 모든 열에 적용하면 둘 중 많아야 하나만 2를 포함하며 {2}, {1}로 1을 달성한다. m>n이면 정의되지 않은 열을 읽게 된다. 이는 인쇄 수식의 반례이고 공개 구현에도 같은 오류가 있는지는 별개다.

**일반해 구성.** 앞 j개 열을 쓴 뒤 각 경로의 크기와 이미 맞힌 환자의 집합을 상태로 둔다. 공집합과 0점으로 시작한다. 다음 열을 버리거나 상한 미만의 경로 하나에 더하면서 위 증분을 환자별로 더한다. 같은 상태에는 최고 점수 및 동률 전임자들을 보존한다. 모든 적법한 배정은 마지막 선택을 제거하면 한 단계 전의 적법한 배정이 된다. 미래 증분은 보존한 상태만으로 결정되므로 귀납적으로 최적성 및 모든 동률이 보존된다. 마지막에 크기 하한을 거르고 상태가 없으면 불가능이다. 다중 소속을 허용하는 확장에는 경로 부분집합을 선택하고 쌍별 교집합 수를 상태에 포함한다. 크기 0, 적중 없음도 같은 전이에 들어간다.

대응 거리의 경우 ({2},{1})과 ({1},{2})에서 항등 순열 비용은 4, 교환 비용은 0이다. 최솟값은 0이고 최소화 순열은 교환이다. 거리는 min을 쓰거나 argmin으로 구한 순열을 목적함수에 대입한다. 같은 열 두 개의 역할을 교환한 두 원인 모형은 이 행렬에서 구별되지 않는다. 따라서 이산 최적화의 해를 실제 발암 유전자라는 판정으로 확대할 수 없다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PathwayExclusivityScore.lean) · 최적 포괄 지시변수의 유일성, 중복 반례와 보정 최댓값, 한 열을 추가할 때의 증분, 순열과 거리의 차이
- [수치·기호 검증 (SymPy)](../certificates/simultaneous-identification-multiple-d-nalpcbi1003054/verify.py) · 서로 다른 비어 있지 않은 집합의 전수 비교, 중복 열, 순열 거리
- 원문 대조 · 식 (7c)의 유전자 첨자 상한 m을 n으로 바꿔야 한다. 크기 조건은 식 (5b) 또는 (6)을 경로마다 유지해야 한다. 순열 대조의 argmin은 대응 자체를 반환한다.
- 문제 분해 (로드맵) · 관측 변이의 인과적 역할과 실제 암종에서의 경로 복원을 확인해야 한다.
- [등록 질문](../problems/simultaneous-identification-multiple-d-nalpcbi1003054.json) · [가정과 증인](../lean/BioProblems/Statements/PathwayExclusivityScore.lean) · [인증서](../certificates/simultaneous-identification-multiple-d-nalpcbi1003054/certificate.json)
- 원문 SHA-256 `d9186594b1900edca7628f2a9fc4d78f245590471ee7d7b804bc567f556175db`

## 종양 면역세포 비율 추정과 이상치 제거 · [fast-robust-deconvolution-tumor-nalpcbi1006976](https://bioproblems.org/api/problems/fast-robust-deconvolution-tumor-nalpcbi1006976)

**부분 해결** · [PMC6522071](https://pmc.ncbi.nlm.nih.gov/articles/PMC6522071/) · Europe PMC 93회 · Eqs. (0.1)–(0.7), Algorithm 1 and Theorem 1

0<α₁<1<α₂, k>0에서 비음수 최소제곱 추정의 반복 상한과 오염된 유전자 관측에서의 세포 구성 추정 정확도를 다룬다. 순위 동점, 오염 수 0과 정규화 불능도 포함한다.

y=Xβ+τ+ε | Uⱼ=min(countⱼ,Uⱼ₋₁) | Lⱼ=min(ceil(α₂Lⱼ₋₁),Uⱼ) | j*=floor(−log α₁/log α₂)+2

**판정**  원문 반복 횟수의 상한을 증명했다. 잔차로 센 이상치 수가 항상 실제 수 이상이라는 설명은 틀리며, 오염을 분리할 수 있는 정확한 행렬 조건을 구했다.

### 별도 수학 논증

**유한 종료.** 첫 회의 U₁은 절대잔차 중앙값을 엄격하게 넘는 수이며 L₁=ceil(α₁U₁)이다. 그 뒤 상한은 감소하거나 같고 하한은 상한에 닿기 전까지만 α₂배 이상 늘어난다. 적합값이 유일하지 않거나 동점이 있어도 이 성질은 유지된다. 정해진 수만큼 행을 고르고 매번 비음수 최소제곱의 해 하나를 택한다. 유한 열의 비음수 결합은 닫힌 다면체 원뿔이므로 최솟값이 존재한다.

U₁=0이면 첫 회부터 일치한다. 알고리즘의 repeat가 한 번 더 실행되어도 둘 다 0이다. 양수일 때 m=ceil(−log α₁/log α₂)라 두면 m≥1이고 α₂ᵐα₁≥1이다. j=m+1까지 멈추지 않았다는 가정에서 Lⱼ≥α₂ᵐα₁U₁≥U₁≥Uⱼ라 모순이다. 첫 회에서 이미 같았어도 두 번째에 min으로 다시 같아진다. 따라서 횟수는 m+1 이하이고 인쇄된 상한도 성립한다. 비율이 정수인 경우 한 회 더 줄어든다. 상한에 닿은 단계 자체에는 기하 하한이 거짓일 수 있다. 예컨대 U₁=1,L₁=1,U₂=0이면 L₂=0이다.

**은폐와 보정 조건.** X=(10,1,1)ᵀ, 실제 β=0, y=(10,0,0)ᵀ, 잡음 0이면 적합값은 50/51이다. 오염된 첫 행의 절대잔차는 10/51이고 나머지는 각각 50/51이다. 첫 상한과 k=2의 검출 수 모두 0이다. 한 행을 버린 전역 최소손실은 첫 행을 버릴 때만 0이다.

일반적으로 잡음 0, 임의의 s개 이하 행 오염에서 모든 비음수 계수를 유일하게 복원할 필요충분조건은 모든 v≠0에 대해 Xv의 비영 행이 2s개보다 많은 것이다. 두 설명의 차이를 취하면 충분성이 따른다. 역으로 조건이 깨지면 v의 양·음 부분을 두 계수로 택하고 차이의 지지집합을 s개 이하씩 둘로 나눠 두 오염 벡터로 흡수한다. 잡음의 유클리드 크기가 ε 이하이고 n−2s개 행 부분행렬의 최소 특잇값 하한이 σ>0이면 s행 절사의 전역해는 참값에서 2ε/σ 이내다. 두 정상 집합의 공통 행에 제한한 뒤 삼각부등식을 적용한다. 이는 적응 반복의 전역 최적성을 가정하지 않는다. 계수 합이 0이면 식 (0.7)은 정의되지 않아 상대 비율을 보고할 수 없다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ImmuneTrimmingBound.lean) · 중단 전 기하 하한의 귀납, 종료 판정, 이상치 은폐와 오차 경계
- [수치·기호 검증 (SymPy)](../certificates/fast-robust-deconvolution-tumor-nalpcbi1006976/verify.py) · 한 행 오염의 비음수 회귀와 절사 손실, 모든 두 행의 독립 예, 정수·비정수 종료 경계
- 원문 대조 · 정리 1 결론은 유효하다. 증명에서 정의되지 않은 0번째 상한과 상한에 잘리는 마지막 단계의 부등식을 보정했다. 식 (0.4) 뒤 참 개수 상한 설명에는 반례가 있다.
- 문제 분해 (로드맵) · 실제 잡음과 오염에서 적응 절사법이 어느 자료에서 올바른 행을 찾아 정확도를 높이는지 검증해야 한다.
- [등록 질문](../problems/fast-robust-deconvolution-tumor-nalpcbi1006976.json) · [가정과 증인](../lean/BioProblems/Statements/ImmuneTrimmingBound.lean) · [인증서](../certificates/fast-robust-deconvolution-tumor-nalpcbi1006976/certificate.json)
- 원문 SHA-256 `a67fd8e1d8f2c1663c16534006b603cb4f3f2adff4b0d10bdc5d61b4644851a3`

## ABL·EGFR 암 변이와 활성 상태의 안정성 · [hierarchical-modeling-activation-mecha-nalpcbi1000487](https://bioproblems.org/api/problems/hierarchical-modeling-activation-mecha-nalpcbi1000487)

**부분 해결** · [PMC2722018](https://pmc.ncbi.nlm.nih.gov/articles/PMC2722018/) · Europe PMC 62회 · Tables 1–2, MM-GBSA, targeted dynamics and binding energies

두 효소의 정상형과 각 두 변이에서 활성 및 비활성 상태의 에너지 차와 전환 기전을 구별한다. 엔트로피와 표의 반올림, 강제 운동과 자유 전이를 포함한다.

G=Egas+Ggbtot−TSsolute | U=k(RMSD−RMSD₀)²/(2N) | Gbind=Gcomplex−Gprotein−Gligand

**판정**  두 효소의 변이 네 가지 모두 정상형보다 활성 상태 쪽으로 에너지 차가 이동한다. ABL 표의 합산 오류를 고쳐도 방향은 유지된다. 전환 속도는 이 차이만으로 정해지지 않는다.

### 별도 수학 논증

표의 합계 행을 입력으로 삼고 활성에서 비활성을 뺀다. ABL의 정상형, T315I, L387M은 각각 14.45, −16.08, −31.70이고 EGFR의 정상형, T790M, L858R은 −182.98, −216.92, −229.19 kcal/mol이다. 각 변이의 활성화 차에서 정상형 차를 빼면 활성 상태에서의 변이 효과와 비활성 상태에서의 변이 효과의 차를 얻는다. 이 이중 차이는 네 경우 모두 음수다. 결합 자유에너지를 비교할 때 같은 리간드의 항은 차분에서 소거되지만 단백질 자체의 항은 남는다.

표 1의 정상형 활성 구성항 −7940.54−1548.94+3040.95는 −6448.53이다. 인쇄값 −6448.44와의 차이가 네 수의 최대 반올림 오차 합 0.02를 넘는다. 구성항을 채택하면 정상형 차는 14.36이고 순위는 유지된다. 표 2 정상형 비활성은 한 구성항이 소수 첫째 자리까지만 실려 있어 0.05 차이를 같은 오류로 단정할 수 없다. 이 검산은 반올림을 다루며 분자동역학의 표본오차를 평가한 것은 아니다.

온도 고정의 두 상태 평형에서 활성 대 비활성 확률비는 exp(−ΔG/RT)다. 정방향·역방향 속도 a,b 모두에 양의 t를 곱하면 활성 분율 a/(a+b)는 보존되지만 이완 시간은 1/t배가 된다. 강제 운동의 기준 RMSD가 움직이면 포텐셜의 시간 변화에 −k(RMSD−RMSD₀)·RMSD₀′/N이 더해진다. N>0이고 강제 계수가 0이거나 차가 0이면 이 항은 0이다. 따라서 에너지 순위와 강제 궤적만으로 자연 전환 속도나 특정 중간체의 필수성을 확정하지 않았다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/KinaseActivationContrast.lean) · 에너지 순환식과 반올림 반례, ABL 합산 보정, 순서 보존 및 전환율 비식별성
- [수치·기호 검증 (SymPy)](../certificates/hierarchical-modeling-activation-mecha-nalpcbi1000487/verify.py) · 두 표의 12개 상태와 네 변이 대조, 강제 운동 에너지의 양쪽 미분
- 원문 대조 · 표 1 정상형 활성 Egas의 인쇄 합계가 구성항과 0.09 kcal/mol 차이 난다. 구성항 기준 보정이다. 각주 T3135I는 열 머리글 T315I와 다르다.
- 문제 분해 (로드맵) · 자유 전환의 실제 경로, 중간체와 활성화 속도를 독립적으로 확정해야 한다.
- [등록 질문](../problems/hierarchical-modeling-activation-mecha-nalpcbi1000487.json) · [가정과 증인](../lean/BioProblems/Statements/KinaseActivationContrast.lean) · [인증서](../certificates/hierarchical-modeling-activation-mecha-nalpcbi1000487/certificate.json)
- 원문 SHA-256 `01c0e56da0abd47aff55924d448d1e788dd210853c50768fd726b2e01e8d0dde`

## 칼륨 결합제와 체내 재분배·배설 · [potassium-homeostasis-therapeutic-inte-01002psp413084](https://bioproblems.org/api/problems/potassium-homeostasis-therapeutic-inte-01002psp413084)

**부분 해결** · [PMC10864923](https://pmc.ncbi.nlm.nih.gov/articles/PMC10864923/) · Europe PMC 2회 · Model development, six balance ODEs, circadian renal function and Table 1

위장관·혈액·세포외·세포내 칼륨과 자유·결합 약물의 비음수 동역학을 다룬다. 주야 변화, 신기능 저하, 섭취, 실제 환자 배설과 재분배를 유지한다.

g′=u−dg−G−q, b′=G−B−F(t)b, e′=B−E, i′=E | z′=w−hz−q, c′=q−hc | F(t)=rf·(eGFR/60)·(1−p cos(πt/12))

**판정**  주야 변화와 결합을 함께 둔 여섯 방정식에서 신장 배설이 0이어도 일정한 주기의 입력에 대응하는 유일한 주기 상태가 존재하며 모든 초기 상태를 끌어당긴다. 배설과 재분배의 균형을 분리했다.

### 별도 수학 논증

**불변 영역.** 각 농도에 해당 부피를 곱해 양 g,b,e,i,z,c로 바꾼다. 마지막 둘은 자유·결합 상태의 결합제이고 원문의 1 대 1 결합 단위를 쓴다. G=αg−βb, B=γb−δe, E=ηe−ξi, q=kgz−ℓc이며 k는 결합 상수를 위장관 부피로 나눈 값이다. 교환율, 소화관 배출률 d,h는 양수, k,ℓ≥0, F≥0이고 |p|≤1로 둔다. 입력 u,w는 같은 주기 T(24시간의 양의 정수배)를 갖고 구간별 연속이며 비음수이고 유계다. 각 변수가 0일 때 미분계수는 비음수이다. 칼륨 S=g+b+e+i+c는 S′=u−dg−Fb−hc, 총결합제 Z=z+c는 Z′=w−hZ다. 따라서 유한 시간 발산이 없다.

**주기해.** Z의 한 주기 사상은 기울기 exp(−hT)<1인 아핀 함수라 유일한 주기해 Z*가 있다. Z=Z*에 제한하고 (g,b,e,i,c)를 비교한다. 두 해의 결합항 차는 k(Z−c)Δg−(kĝ+ℓ)Δc이다. 따라서 차의 선형 방정식은 비대각항이 비음수이다. 가중치 (1,1+x,1+x+y,1+x+y+z₀,1)에 대해 x=d/(2α), y=βx/(2γ), z₀=δy/(2η)라 두면 행렬의 가중 열합은 순서대로 −d/2, −βx/2−F(1+x), −δy/2, −ξz₀, −h이다. 모두 균일하게 음수다. 각 절댓값의 위쪽 우미분을 취해 더하면 가중 거리 D는 D⁺≤−λD를 만족한다. λ는 F를 0으로 둔 위 손실을 해당 가중치로 나눈 최솟값이다. T 후 수축률은 exp(−λT)이다. 비음수 사분공간에 0≤c≤Z*(0)을 부과한 닫힌 완비 집합에서 수축 사상 정리가 존재와 유일성을 준다.

일반 시작점은 주기해를 비교 대상으로 놓고 Δq에 kĝΔZ를 더한다. ĝ는 주기해라 유계이고 ΔZ는 exp(−ht)로 감쇠한다. 추가항을 적분인자로 처리하면 두 감쇠율이 같을 때도 t exp(−ht)가 0에 가므로 수렴한다. 유한 횟수의 주기적 순간 섭취도 동일량의 평행이동이라 수축을 깨지 않는다.

**재분배와 배출.** 주기 평균을 꺾쇠로 쓰면 ⟨E⟩=⟨B⟩=0, ⟨G⟩=⟨Fb⟩, ⟨u⟩=d⟨g⟩+⟨Fb⟩+h⟨c⟩다. F=0이면 ⟨g⟩=(⟨u⟩−h⟨c⟩)/d이고 나머지 세 평균은 교환율 비를 차례로 곱해 정해진다. F가 상수이면 ⟨b⟩=α⟨g⟩/(β+F)이다. 변동 F에서는 ⟨Fb⟩를 단순히 두 평균의 곱으로 놓을 수 없다. 결합제가 없을 때는 주기 상태에서 Z=0이다. 두 소실 경로가 모두 없는 경우 양의 평균 입력으로 주기해가 존재하지 않으므로 양의 소화관 소실 가정이 중요하다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PotassiumBinderCycle.lean) · 총 칼륨과 결합제 수지, 결합항 차의 전개, 가중 열합 네 개와 결합체 손실, 고정점 유일성과 신장 배설 0 경계
- [수치·기호 검증 (SymPy)](../certificates/potassium-homeostasis-therapeutic-inte-01002psp413084/verify.py) · 비음수 경계 여섯 면, 일주기 평균, 부피 환산 뒤 야코비안의 다섯 열과 결합항
- 원문 대조 · 농도에 각 부피를 곱해 원문 수송항의 단위를 대조했다. 결합체는 칼륨 총량과 결합제 총량에 각각 한 번씩 들어가며 여섯 식의 부호 모순은 없었다.
- 문제 분해 (로드맵) · 실제 환자별 매개변수와 비주기적 섭취, 투석 구획을 추가한 임상 자료에서 재분배 및 배설량을 검증해야 한다.
- [등록 질문](../problems/potassium-homeostasis-therapeutic-inte-01002psp413084.json) · [가정과 증인](../lean/BioProblems/Statements/PotassiumBinderCycle.lean) · [인증서](../certificates/potassium-homeostasis-therapeutic-inte-01002psp413084/certificate.json)
- 원문 SHA-256 `7e3927aa4f9e60bf9162e1e5f4e53ff5b8d2e25c870d43dd3cbba186774d156d`

## 비강 투여 뒤 모약물과 대사체의 시간 변화 · [intranasal-diamorphine-population-phar-01002psp413186](https://bioproblems.org/api/problems/intranasal-diamorphine-population-phar-01002psp413186)

**부분 해결** · [PMC11919270](https://pmc.ncbi.nlm.nih.gov/articles/PMC11919270/) · Europe PMC 2회 · Eqs. (1)–(2), Table 3 and supporting model PSP4-14-435-s001, LONGITUDINAL

소아의 비강 투여와 비교 경로에 대해 양의 속도와 구획 부피, 생체이용률, 성숙도·체중 차이와 반복 투여를 포함한다. 실제 관측의 설명과 수학적 식별성을 구분한다.

a=ka1, b=k12, c=k23, d=k34, e=k43, f=CL/V3 | H(s)=Dabc(s+e)/[V3(s+a)(s+b)(s+c)(s²+(d+e+f)s+ef)] | AFE=ΣwᵢRᵢ/Σwᵢ

**판정**  모약물에서 두 대사체로 이어지는 전체 선형계의 해와 총노출량·평균 도달시간을 유도했다. 마지막 대사체만 관측하면 앞의 세 속도를 교환해도 농도 곡선이 같다.

### 별도 수학 논증

보충자료의 depot과 A1–A4를 함께 둔다. D는 해당 경로의 생체이용률을 이미 반영한 유입량이다. 초기 상태 (D,0,0,0,0)에서 저장량은 D exp(−at)이다. A1, A2는 직전 상태로부터 a,b만큼 들어오고 b,c로 빠져나간다. A3′=cA2−(d+f)A3+eA4, A4′=dA3−eA4다. 표의 체중과 성숙도, 임의효과는 개인별로 고정된 양의 계수에 들어간다. 모든 상태가 비음수이고 총량은 fA3의 속도로 감소한다.

A3/V3의 라플라스 변환이 H다. 분모 이차식의 판별식은 (e−f)²+d(d+2e+2f)이고 두 근은 합이 음수, 곱이 양수라 음수다. 모든 고유값의 실수부가 음수이므로 적분은 H(0)=D/CL이다. D>0이면 −H′(0)/H(0)=1/a+1/b+1/c+(1+d/e)/f다. D=0이면 해는 영이고 정규화한 시간은 정의되지 않는다. 동일 속도가 있어도 행렬 M의 지수 exp(Mt)를 사용하면 해가 유효하다. 간격 τ>0에서 반복되는 동일 입력 벡터 v에 대해 직후 상태는 (I−exp(Mτ))⁻¹v로 수렴한다. 이는 고유값 절댓값이 1 미만인 등비급수다. 한 주기 면적도 수지로 D/CL이다. 마지막 대사체의 H는 a,b,c의 순열에 불변이지만 모약물 및 중간체 관측에는 일반적으로 그 대칭이 없다.

표 3의 반올림한 비율에 6,6,6,12의 가중치를 적용하면 최고농도는 1.076, 노출량은 0.838이다. 본문이 보고한 1.06과 0.83 중 첫 차이는 개별 비율과 최종값 반올림 오차 합 0.01보다 크다. 같은 표본수 가정 아래에서의 불일치이며 실제 집계 시 결측이나 다른 가중치가 있었는지 원자료가 필요하다. 단위가 일치한 양의 관측값에서만 비를 계산하고, 관측 구간은 하한≤중앙값≤상한을 만족하도록 원 표본에서 재산출해야 한다. 인쇄값만으로 수치를 임의 교체하지 않았다. 이 결과는 임상 사용량을 정하는 근거가 아니다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ParentMetaboliteResidence.lean) · 총량 보존, 적분 노출량, 속도 교환 대칭, 소실근 판별식, 구간 모순과 올바른 순서 조건
- [수치·기호 검증 (SymPy)](../certificates/intranasal-diamorphine-population-phar-01002psp413186/verify.py) · 보충자료의 다섯 상태 행렬 역산과 극점, 면적과 평균 시간, 중복 속도, 표의 범위 검산
- 원문 대조 · 표 3 소아 관측 AUC 중앙값 1.794와 구간 0.608–0.350은 양립할 수 없다. 양 끝을 뒤집어도 복구되지 않는다. 최고농도 열의 단위도 서로 다르다.
- 문제 분해 (로드맵) · 원 관측 단위와 구간을 확인한 뒤 연령별 실제 농도 분포, 반복 노출과 개인차를 검증해야 한다.
- [등록 질문](../problems/intranasal-diamorphine-population-phar-01002psp413186.json) · [가정과 증인](../lean/BioProblems/Statements/ParentMetaboliteResidence.lean) · [인증서](../certificates/intranasal-diamorphine-population-phar-01002psp413186/certificate.json)
- 원문 SHA-256 `8ef39ca594f9c7e626b94955aed50ab4f95e175da95b5d325cad0b2baabe4a53`

## 소아 피부 혈관기형 치료의 약물 노출 비교 · [population-pharmacokinetics-exposure-r-01002psp470050](https://bioproblems.org/api/problems/population-pharmacokinetics-exposure-r-01002psp470050)

**부분 해결** · [PMC12439283](https://pmc.ncbi.nlm.nih.gov/articles/PMC12439283/) · Europe PMC 2회 · Eqs. (1)–(3), Tables 2–3, exposure matching and efficacy

소아와 성인의 최고농도 및 30분 노출량, 기준 범위 내 비율, 효과와 안전성을 모두 고려한다. 표의 세 후보 최적성과 실제 임상 최적성은 별도로 판정한다.

Pped=Padult·(sizeped/sizeadult)^θ | F1=1+θstudy·STUDY | log(P/(1−P))=β₀+β₁X

**판정**  원문의 세 노출 비교 후보 중 첫 후보는 지배된다. 나머지 두 후보의 우열이 뒤집히는 정확한 가중치 경계와 두 지표 동시 충족률의 가능한 전 범위를 계산했다.

### 별도 수학 논증

표 3 열 순서대로 일률 체중 기준, 체중 구간 기준, 체표면적 기준을 1,2,3이라 하자. 최고농도 절대편차, 30분 곡선하면적의 절대편차, 후자의 범위 이탈률을 0.01%p 단위로 바꾸면 (240,1670,5000), (162,1300,2500), (263,1220,830)이다. 최고농도의 범위 이탈률은 모두 같아 순위에서 소거한다. 비음수 가중치 x,y,z의 합이 양수이면 2가 1보다 항상 좋고, 3과 2의 손실 차는 101x−80y−1670z다. 음수면 3, 양수면 2, 0이면 동률이다. 전부 0이면 세 후보가 동률이다. 이는 추가한 선형 평가 기준의 전 범위이며 저자의 임상 효용을 가정하지 않는다.

최고농도와 곡선하면적이 각각 범위에 드는 비율 A,B를 알 때 동시 비율 J의 필요충분조건은 max(0,A+B−1)≤J≤min(A,B)이다. 네 칸에 J,A−J,B−J,1−A−B+J를 놓으면 충분성도 확인된다. 인쇄 자릿수에서 가능한 구간은 16.7–50.0%, 41.7–66.7%, 58.4–66.7%다. 3의 하한은 1의 상한을 넘지만 2와 3의 순서는 양방향 모두 가능하다. 주변 분포의 반올림 오차도 1과 3의 분리를 지우지 못한다.

양의 체격 비와 F1>0일 때 식 (1)과 (2)는 양의 크기를 유지한다. 식 (3)에서 P′=β₁P(1−P)라서 양의 기울기는 증가를 뜻한다. 유한한 노출에서 P는 1에 닿지 않고, 기울기가 0이면 평탄하다. 따라서 효능과의 양의 상관만으로 유한한 내부 최적값을 결정할 수 없다. 치료 권고를 제시하지 않는다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/VascularExposureTradeoff.lean) · 첫 전략의 지배 관계, 선택 경계와 동률, 동시 충족률의 상하한 및 비식별성
- [수치·기호 검증 (SymPy)](../certificates/population-pharmacokinetics-exposure-r-01002psp470050/verify.py) · 세 후보 손실 및 경계, 주변 비율에서 얻는 가능 구간, 로지스틱 미분
- 원문 대조 · 표 3의 각 열은 서로 다른 요약 지표다. 개별 지표와 공동 성공률을 혼동하지 않았다. 식 (1)–(3)의 부호 오류는 발견하지 못했다.
- 문제 분해 (로드맵) · 연령별 실제 공동분포, 안전성 및 임상 효용을 함께 반영한 최적성은 이 표만으로 결정되지 않는다.
- [등록 질문](../problems/population-pharmacokinetics-exposure-r-01002psp470050.json) · [가정과 증인](../lean/BioProblems/Statements/VascularExposureTradeoff.lean) · [인증서](../certificates/population-pharmacokinetics-exposure-r-01002psp470050/certificate.json)
- 원문 SHA-256 `43cb34a2d62dad4442d974462a8d089403bbca87e081ac92ce510ac2661c6ce4`
