# Track B · 25 · 원논문 수식과 해결 범위

공개 질문과 수학 명제의 원문은 각 JSON에 그대로 두었다. 아래의 해석적 논증은 별도로 작성했으며 Lean과 SymPy의 검증 범위는 항목별로 명시했다. 원논문의 수학적 주장을 독립적으로 재검토한 결과다. 임상 처방이나 저자가 남긴 미해결 추측의 최초 해결을 주장하지 않는다.

## 종양에서 성장인자 생산 세포와 비생산 세포가 공존하는 조건 · `evolutionary-game-theory-growth-1038bjc2013336`

[Evolutionary game theory of growth factor production: implications for tumour heterogeneity and resistance to therapies](https://doi.org/10.1038/bjc.2013.336) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC3749558.1/PMC3749558.1.xml) · [NIH iCite 인용 45회](https://icite.od.nih.gov/api/pubs?pmids=23922110)

Methods and Results, πC, πD, Eqs. (1)–(5), five stability cases.

All finite n≥1, costs positive, weakly unimodal positive increments incl. logistic and normalized case. Endpoints, equality, interior and basins, approximation and relation to treatment resistance. Do not equate the idealized game with the biological cause.

성장인자를 만드는 종양 세포와 만들지 않는 세포가 어떻게 공존하며 치료 내성과 어떤 관련이 있는가?

혼합 집단에서 공존하는 조건과 경계 예외를 분류했다. 식 (5)의 기울기 계수도 바로잡았다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ProducerPolymorphism.lean) 범위는 두 세포 집단의 경계 반례, 안정한 내부점의 예와 감소 구간의 존재 조건, 근사식 판별식이다.
- [수치·기호 검증 (SymPy)](../certificates/evolutionary-game-theory-growth-1038bjc2013336/verify.py) 범위는 로지스틱 증가분, n=1~8의 베른슈타인 미분식과 공존점이다.

비용을 c, 한 명 더 생산할 때의 이득을 dⱼ라 한다. 유한한 집단 크기 n에서 β는 계수 d₀,…,dₙ₋₁의 베른슈타인 다항식이다. n=1 또는 모든 증가분이 같으면 β가 상수이고 비용과 같을 때 전 구간이 정지한다. 다르면 흐름 전체가 같은 방향이다.

그 외에는 β′의 계수가 (n−1)(dⱼ₊₁−dⱼ)이다. 양의 계수만 있거나 음의 계수만 있으면 열린 구간에서 단조다. 0 계수는 건너뛴다. 양수 뒤에 음수가 오는 경우 x/(1−x)=t로 놓고 공통 양의 인자를 제거한 뒤 마지막 양의 항의 차수만큼 t로 나눈다. 양의 부분은 감소하거나 일정하고 음의 부분은 엄격히 감소한다. 양 끝의 부호는 서로 달라 내부 최대점이 정확히 하나다. 따라서 끝점도 허용한 최대점 p에 대해 **안정한 내부 공존점이 있을 필요충분조건은 β(1)<c<β(p)** 이다. 감소 구간에서의 존재와 역방향은 Lean의 중간값 정리로 확인했다. 증가 구간에 불안정 분리점이 생길 조건은 β(0)<c<β(p)이다.

나머지 경우도 x′의 부호가 해를 결정한다. 뿌리 사이에서 β>c이면 오른쪽, 작으면 왼쪽 끝으로 수렴한다. 다항식의 유일성 때문에 경계를 통과할 수 없고 비영 속도에서 멈출 수도 없다. 내부 최대값과 비용이 같을 때는 오른쪽에서만 그 점으로 접근한다. 경계가 뿌리이면 한쪽에서의 부호로 판정한다. n=2, k=1/2, s=2log 2일 때 이득은 1/3, 2/3, 8/9 순이고 c=1/3이면 전 내부에서 음의 방향이다. 따라서 x=0은 등호에서도 점근 안정하고 내부 최대점은 없다. 같은 예에서 c=5/18이면 공존점은 1/2이다. 비용을 바꾸면 이 공존점을 잃을 수 있어 혼합 비율 변화만으로 내성처럼 보이는 선택 효과가 가능하다.

정규화 폭 B=b(1)−b(0)에 대해 식 (4)의 대리 방정식은 z=exp(ns(h−x)), C=cB에서 sz/(1+z)²=C다. 따라서 z=(s−2C±√(s²−4sC))/(2C), x=h−log(z)/(ns)이며 0<x<1인 실근만 남긴다. s=2, C=1/2, h=1/2이면 z=1이지만 식 (5)의 인쇄된 근호 안은 음수다. 이것은 근사식만의 교정이다. 고정 s에서 h가 내부이고 n이 짝수, h=1/2일 때 β(1/2)는 최대 이항질량과 증가분 합의 곱 이하라 0으로 간다. 도함수 근사는 s/4로 남아 일반적인 균등 근사 주장도 성립하지 않는다. 실제 원인의 판별은 이 선택 모형만으로 끝나지 않는다.

실제 종양에서 이질성을 유지하는 원인과 성장인자 억제 치료 뒤 내성의 원인은 미확정이다.

## 항암제에 따른 면역 활성과 억제의 균형 · `delicate-balances-cancer-chemotherapy-fimmu202001376`

[Delicate Balances in Cancer Chemotherapy: Modeling Immune Recruitment and Emergence of Systemic Drug Resistance](https://doi.org/10.3389/fimmu.2020.01376) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC7338613.1/PMC7338613.1.xml) · [NIH iCite 인용 23회](https://icite.od.nih.gov/api/pubs?pmids=32695118)

Model (1)–(5), (6)–(10), Results on scheduling and drug resistance.

Nonnegative states with positive rate constants, net immune exhaustion positive in the fitted model. All constant inputs including zero and saturation, steady solutions, variable schedules, immune recruitment and causes of resistance.

항암제의 직접 효과와 면역세포 활성·억제가 어떻게 함께 종양 성장과 내성을 결정하는가?

지속 주입에서 양의 종양 평형이 존재하는 조건과 불안정성을 도출했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ImmuneBalance.lean) 범위는 청소율의 한계, 면역 균형의 단조성, 종양 성장률 순서와 3차 안정 부등식이다.
- [수치·기호 검증 (SymPy)](../certificates/delicate-balances-cancer-chemotherapy-fimmu202001376/verify.py) 범위는 면역 부분 특성다항식, 양의 종양 평형의 행렬식과 청소율 역산이다.

상수 입력 u부터 분리한다. 유한한 평형을 가지려면 u<k₁이고 C=uk₂/(k₁−u)가 유일하다. u≥k₁이면 모든 유한 C에서 농도가 엄격히 증가한다. u=0이면 C=X=I=T=0, Y≥0인 평형선만 남고 종양의 침입률은 양수다.

0<u<k₁에서 q=1/(1+C/k_l), D=k_m C, r=D/q, L=k_e T+k_f C+k_h, S=C/(1+C/k_i)라 두자. 평형에서 I=rY, X=I(L+k_gY), S=rY(k_j+k_kY)(L+k_gY)다. 마지막 우변은 0에서 무한대까지 엄격히 증가하므로 T마다 정확히 하나의 양의 Y가 있다. k_e>0일 때 Y는 T에 대해 연속이고 엄격히 감소하며 0으로 간다. 연속성은 양의 도함수에서, 극한은 Y≤S/(r k_j L)에서 나온다. 따라서 종양의 단위 성장률 G(T)=k_a−k_b C/(k_c+T)−k_d rY(T)는 엄격히 증가하고 극한은 k_a다. 양의 종양 평형은 G(0)<0일 때에만 정확히 하나다. 등호에서는 추가 평형이 없고 선형화의 영 고유값을 안정으로 세지 않는다.

A=k_j+k_kY, B=L+k_gY, R=k_g Iq, W=k_kXq로 놓는다. X,I,Y 부분의 특성다항식은 (λ+A)[(λ+B)(λ+D)+R]+W이다. W=k_kYBD<ABD이므로 양의 계수와 3차 안정 조건을 만족한다. 약물 방향 고유값도 음수다. 종양이 없을 때 남은 고유값은 G(0)이다. 양의 종양 평형에서 종양 대각항은 k_b CT/(k_c+T)²>0이며 4변수 특성식은 0에서 음수이고 무한대에서 양수다. 따라서 불안정하다. 인증서에서 이 행렬식을 직접 검사했다.

변동 입력에서는 T(0)>0일 때 log(T(t)/T(0))가 실제 단위 성장률의 시간 적분과 같다. 평형 분류만으로 간헐 투여 실험의 전체 궤적이나 내성이 생기는 원인을 식별할 수 없다. 감사한 식 (1)~(10)에서 이 결론을 바꾸는 부호 오식은 찾지 못했다.

투여 시점에 따라 면역 반응이 변하고 전신 내성이 생기는 기전의 식별이 남았다.

## 적혈구 생성 촉진제의 연속 투여와 최적해 존재 · `optimal-epo-dosing-hemodialysis-patients-00285019014291`

[Optimal EPO dosing in hemodialysis patients using a non-linear model predictive control approach](https://doi.org/10.1007/s00285-019-01429-1) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6858911.1/PMC6858911.1.xml) · [NIH iCite 인용 14회](https://icite.od.nih.gov/api/pubs?pmids=31630225)

Eqs. (1)–(4), Lemma 1, (19)–(25), Theorem 1, Remark 2, NMPC.

All finite control grids, positive volume and clearance, bounded nonnegative rates, regularized finite-dimensional five-stage model and full tracking cost including zero weight. Existence, switches, nonconvexity claim, individualized closed-loop prediction.

연속 투여를 가정한 개인별 적혈구 생성 촉진제의 최적 제어는 어떻게 정하는가?

논문이 생략한 유한 차원 최적해 존재 논증을 보완했다. 주입 속도가 바뀌는 순간에는 농도의 시간 미분이 끊길 수 있다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/EpoWindow.lean) 범위는 속도 전환, 유한 상자의 최솟값, 엄격 볼록 반례, 행렬 곱의 순서와 지표 범위이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-epo-dosing-hemodialysis-patients-00285019014291/verify.py) 범위는 구간별 해, 입력의 이차미분, 수송 행렬의 비교환성과 직교 적분이다.

EPO 농도를 내인성 성분과 외인성 성분 Z로 나눈다. 길이 h의 구간에 속도 u가 일정할 때 Z의 다음 값은 exp(−λh)Z+(1−exp(−λh))u/(Vλ)이다. 격자 바깥에서는 속도 0을 사용한다. 농도는 연속이며 제어 벡터에 아핀이다. 반면 시간 도함수의 점프는 (u오른쪽−u왼쪽)/V다. V=λ=1, 초기 외인성 0, 속도 0에서 1로 바뀌는 예에서 도함수가 0과 1이므로 보조정리 1의 전 구간 연속 미분 주장은 거짓이다. 각 조각에서 매끄럽고 절대연속인 것으로 충분하다.

정규화된 유한 차원 모형에서 초기 외인성 농도는 비음수이고 E는 양의 내인성 농도 이상, 유한한 상한 이하이다. 매끄럽게 한 사망률과 양의 수송 속도 ν, 1/ν는 이 구간에서 유계이고 연속이다. 따라서 다섯 단계의 식 (21)을 합치면 연속인 유계 계수를 가진 선형 비자율계가 된다. 이전 단계의 경계값은 고정된 유한 기저에서 선형함수다. 시간 순서대로 적분한 반복항은 (Mt)ⁿ/n!로 제어되어 기본행렬 급수가 균등 수렴한다. 초기값 항에 이 기본행렬을 곱하고 입력항에 두 시각의 기본행렬을 곱해 적분하면 해다. 계수의 균등수렴과 같은 급수 상계로 해는 제어에 대해 균등 노름에서 연속이다.

식 (22)의 보통 행렬 지수는 교환성 없이 일반적으로 쓸 수 없다. 예컨대 첫 구간에 윗삼각 기본행렬 E₁₂, 다음에 E₂₁을 계수로 쓰면 두 차수에서 시간 순서 곱과 단일 지수의 계수가 다르다. 이는 일반 공식의 반례다. 실제 4단계 N=2, 폭 1에서 수송부 D와 경계부 L도 인증서에서 DL≠LD를 보인다. 속도가 다른 두 시각의 행렬이 교환한다고 가정할 근거가 없다. 비가환 여부와 무관하게 위 기본행렬은 적용된다. 또 식 (23)과 (24)의 상한 N은 식 (20)의 N개 계수에 맞춰 N−1로 고쳐야 한다. 적분하면 상수 모드만 남는다.

식 (25)의 추적항은 균등수렴으로 연속이고 제어 비용도 연속이다. 따라서 모든 유한 격자와 비어 있지 않은 닫힌 유계 제어 상자에서 전역 최소값을 얻는다. Lean은 이 마지막 콤팩트성 논증을 확인했다. 추적 가중치 0에서는 양의 가중 제곱합만 남아 엄격 볼록이고 유일한 해는 영벡터다. 따라서 비선형이라는 이유만으로 언제나 비볼록이라는 주석 2의 추론은 성립하지 않는다. 이 존재 정리로 개인별 폐루프 제어의 결과를 보증할 수는 없다.

개인별 반복 예측 제어에서 관측값이 바뀔 때의 최적 입력 선택과 목표 추적 검증이 남았다.

## 줄기세포 성장에서 두 안정 상태가 함께 생기는 조건 · `regulatory-feedback-effects-tissue-growth-210900123`

[Regulatory Feedback Effects on Tissue Growth Dynamics in a Two-Stage Cell Lineage Model](https://arxiv.org/abs/2109.00123) · [원문](https://arxiv.org/src/2109.00123) · [OpenAlex 인용 3회](https://openalex.org/W3198408907)

PA, c0ODE, ODEA, FX, slow proliferation preceding pstarnu and muless, J, detq, Y2, Ypm2 and detX.

All positive dimensionless rates and real Hill m>0, 0<p≤1, physical uniform steady states, stability in the paper’s dispersion test including boundaries and two-mode growth interpretation. Check the claimed upper bound of one stable nontrivial physical state.

모든 실수 힐 지수에서 음성 되먹임의 세기별로 줄기세포 조직의 성장 상태가 원문의 위상도대로 결정되는가?

같은 조건에서 양의 줄기세포 비율을 가진 안정 평형 두 개가 존재해 원문의 최대 한 개라는 상한이 깨진다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/LineageDoubleGrowth.lean) 범위는 서로 다른 두 물리적 근의 존재와 행렬식 부호, 접힘 판별식의 오류와 보정이다.
- [수치·기호 검증 (SymPy)](../certificates/regulatory-feedback-effects-tissue-growth-210900123/verify.py) 범위는 세 근의 정확한 분리, 안정성 행렬식과 접힘 조건이다.

차원 없는 분비율을 u, 분열률을 v, 농도를 X라 둔다. 원문은 실수 m>0 전체에 대해 v<1이면 물리적으로 가능한 안정한 비자명 균일 상태가 최대 하나라고 명시한다. 이 상한이 틀리므로 제시된 보편적 위상도는 성립하지 않는다. 조직이 유한 크기에 수렴하거나 지수적으로 자라는 관찰 자체를 부정하지는 않는다.

평형의 두 식은 c=2p/(1+Xᵐ)−1, X(1+vc)=u(1−c)이다. d=γ=D=1, u=99/100, v=1/10, p=999/1000, m=3/2로 두고 X=z², z>0을 대입한다. 두 번째 식의 잔차에 50000(1+z³)을 곱하면
F=45000z⁵−99000z³+54990z²−99.
0, 1/20, 9/10, 99/100에서 부호는 −,+,−,+다. 첫 구간과 마지막 구간에 각각 근이 있으며 둘 다 0<c<1이다. 평형에서 원문 detq의 q=0 대괄호에 100000(1+z³)을 곱한 값은 F′/z=225000z³−297000z+109980이다. 첫 구간에서는 음의 항의 절댓값이 14850 이하이고 마지막 구간에서는 함수가 증가하며 왼쪽 값이 양수다. 이 중간값 정리와 양수 판정은 Lean이 직접 증명했다. 중간의 불안정근은 인증서가 분리했다.

각 근의 선형화에서 공통 허수 대각항을 빼면 대각합은 −2vc−1−q²이고 행렬식은 q=0 값에 vcq²를 더한다. 따라서 두 근은 모든 실수 q에 대해 논문의 안정 판정을 통과한다. 특히 균일한 교란의 실제 2변수 선형화에서도 두 안정점이 있다. c가 서로 달라 균일 내부의 두 성장률 vc도 다르다. 이동 경계 전체의 비선형 안정까지 주장하지 않는다.

보정된 판정법은 0<Xᵐ<2p−1인 양의 근만 모아 각 근의 행렬식 부호를 검사하는 것이다. p≤1/2이면 이런 근이 없다. X=0은 p=1, c=1에서 별도로 검사하고 c=0은 X=u다. 행렬식 0은 선형 판정 보류다. Y=Xᵐ, A=1−v, B=mp(1+v)+(2−3p)v+p−2, C=(1−p)(1−v+2pv)로 쓰면 접힘을 판정하는 이차식은 Q=AY²−BY+C다. u=X(1−v+2pv+AY)/(2(1−p+Y))를 미분하면 du/dX=Q/[2(1−p+Y)²]이고 detX의 괄호는 Q/[(1+Y)(1−p+Y)]다. 원문의 Ypm 두 곳에서 근호 안 B²+C를 B²−4AC로 고쳐야 한다. A=0에서는 −BY+C=0을 직접 푼다. B=0이면 C의 영 여부로 전부 혹은 공집합이다. 이 보정과 별개로 두 안정근 반례는 원래 미분방정식에서 직접 나온다.

## 종양량과 투약량을 동시에 제한할 때 최적해 존재 · `optimal-control-problem-mixed-control-260621765`

[Optimal Control Problem with Mixed Control and State Constraints for Cancer Chemotherapy and Treatment Optimization](https://arxiv.org/abs/2606.21765) · [원문](https://arxiv.org/src/2606.21765) · [OpenAlex 인용 3회](https://openalex.org/W7165611667)

Eqstate, PC, H1–H2, state constraint, cost, problem P and existence solution of P.

All data satisfying the paper’s assumptions incl. admissible boxes, nonnegative state cap a.e. and positive cost weights. Does P always admit a minimizer? Check state feasibility, initial trace and feasible-case attainment.

종양량과 약물 농도를 동시에 제한한 원문 문제에서 최적해가 언제나 존재하는가?

투약 범위가 허용돼도 초기 종양량이 상한을 넘으면 해가 없다. 논문의 존재 정리에 실현 가능 조건이 빠졌다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/InvasionFeasibility.lean) 범위는 상태 잔차와 초기 연속성에 의한 불가능성, 콤팩트한 실현 집합에서의 존재이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-control-problem-mixed-control-260621765/verify.py) 범위는 외향 법선 부호, 농도 제약과 공간 적분, 등호 사례이다.

제어 상자가 비어 있지 않다는 가정은 상태 제약의 실현 가능성을 보장하지 않는다. 공간 (0,1), T=1, m=1, r=1, q=2, ρ₁=4, ρ₂=2, p_c=8/3을 취한다. H1과 H2의 세 번째 경우이고 ρ₁+1>2ρ₂다. D=K₁=K₃=α₀=λ=1로 둔다. 초기 밀도 w=1+x(1−x), K₂=2/w+w³+1은 매끄럽고 유계이며 양수다. a=b=1은 허용된 상자다.

유일하게 허용된 제어 1에서 시간에 무관한 w는 −w″=2=K₂w−w⁴−w를 만족하고 양 끝에서 −∂ₙw=1=w²다. 적분 ∫w²=41/30이다. ζ≡1을 택하면 모든 시각에 제약을 어긴다. 같은 초기값에서 다른 해를 허용하거나 상자를 [0,2]로 넓혀도 결과는 같다. L² 초기 연속성으로 양의 길이의 시작 구간 전체가 금지되기 때문이다. 거의 모든 시각에서 허용된다면 임의의 짧은 시작 구간에도 허용 시각이 있어야 한다. Lean의 capOK는 이 필요조건만 사용한다. 따라서 무조건적인 최적해 존재 명제에는 적법한 반례가 있다.

보정하려면 실현 가능한 제어가 적어도 하나 있고 최소화 수열의 부분열을 따라 상태가 약하게 수렴하며 극한 제어에 대응한다는 조건이 필요하다. 예컨대 p_c>1인 유계 상자는 약점렬 콤팩트하고, L² 시공간의 매시각 노름 제한 집합은 볼록이고 강하게 닫혀 있다. 강수렴 부분열은 거의 모든 시간에서 공간 L²로 수렴하므로 닫힘이 따른다. 따라서 약하게도 닫혀 있다. 두 비용 항의 약한 하반연속성으로 극한에서 최솟값을 얻는다. 이 논증은 상태사상의 약점렬 연속성을 가정하며 그에 대한 원논문의 보조정리를 새로 검증한 것은 아니다. Lean에서는 연속 비용과 콤팩트 실현 집합의 경우를 증명했다. 같은 단일 제어에서 ζ=41/30이면 등호도 허용되므로 최적 비용은 127/120이다.

## 전립선 종양 모형의 평형 수렴과 속도 상한 · `long-time-dynamics-phase-field-201011108`

[Long time dynamics of a phase-field model of prostate cancer growth with chemotherapy and antiangiogenic therapy effects](https://arxiv.org/abs/2010.11108) · [원문](https://arxiv.org/src/2010.11108) · [OpenAlex 인용 2회](https://openalex.org/W3093490524)

phi–initial, ass 1, weak form phi1–initial1, e10b, main/e49, w–z, e40.

Every L² datum claimed, including physical initial data, mixed boundary conditions, both convergence to the specified steady state and exact prefactor, rate and non-strict coefficient threshold. Test weak and strong formulations separately.

전립선 종양 모형이 지정된 정상상태에 수렴하며 제시된 계수와 속도의 지수 상한을 만족하는가?

영이 아닌 정상해와 영양분의 일시 증가가 각각 무조건 수렴과 명시된 지수 상한을 반박한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/NutrientTransient.lean) 범위는 정상 반응항과 영양분 모드, 지수 상한 위반, 약형 시험함수 누락, 가중 감쇠 부등식이다.
- [수치·기호 검증 (SymPy)](../certificates/long-time-dynamics-phase-field-201011108/verify.py) 범위는 시간·공간 미분 잔차, 혼합 경계, 초기값과 평균 모드 적분이다.

정리 main은 지정된 정상상태로의 무조건적인 수렴과 계수 조건 아래 명시된 초기 노름 계수의 지수 상한을 함께 주장한다. 두 주장에 각각 반례가 있다. 먼저 약형 p1을 문자 그대로 읽으면 우변의 α_h에 시험함수가 빠져 영 시험함수에서도 양수다. 원래 강형대로 (α_h+α_ch φ)ψ로 바로잡고도 다음 반례가 남는다.

구간 (0,π)에서 첫 고유값은 1이다. 확산계수, γ 세 개, α 두 개, M, m_ref, ρ, A, σ_l, σ_r 모두 1로 놓으면 m(σ)=1이다. S_h=1, S_c=9, s=8−8sin x, w=φ=e^(−t)sin x, u=1+(2w−1)/3으로 둔다. 입력은 유계이고 s는 0 이상 S_c 이하다. f=0이다. p=1, σ=1+y로 놓고
y=e^(−t)[4t−(1−e^(−4t))cos(2x)]
를 대입하면 y_t−y_xx+y=8e^(−t)sin²x이다. w는 양 끝에서 0이고 y와 p의 법선미분도 0이다. 시작 시 y=0이며 σ≥1은 1−exp(−4t)≤4t로 확인된다. 인증서가 세 잔차와 경계를 계산한다.

계수 부등식은 1>0으로 엄격하고 인쇄된 β는 1/2이다. 초기 노름 합은 √(π/2)이다. t=1에서 평균 y가 4/e이므로 코시·슈바르츠 부등식에 의해 그 공간 노름만으로도 4√π/e가 하한이다. 이는 초기 합보다 크다. 따라서 지정된 계수로는 어떤 양의 감쇠율도 불가능하다. 문턱 등호에서는 인쇄된 최솟값 공식 자체가 0을 준다.

별도로 S_c=S_h=1, s=0, σ=p=1, w=sin(x)/2, u=1+[2w−1−1/(2(1−w))]/3이면 유계 입력에서 f=−1/[2(1−w)]이므로 −w″+2w(1−w)f=0이다. 이 비영 정상해는 e49가 요구하는 영 위상으로 수렴하지 않는다. 이 예에는 속도 조건을 적용하지 않는다.

보정된 충분조건은 물리 범위 0≤w≤1에서 L=λλ₁−2‖f‖∞>0이다. W,Y,Z를 각각 w,y,p−p∞의 공간 L² 노름이라 하면 에너지 부등식에서 W′≤−LW, Y′≤KW−gY, Z′≤JW−γ_p Z를 얻는다. 여기서 g=min(γ_h,γ_c), K=‖S_c−S_h−s−γ_ch σ∞‖∞, J=|α_ch|이다. 노름이 0인 경우 제곱합에 ε를 더해 미분한 뒤 ε를 0으로 보낸 적분 부등식을 쓴다. 0<B<min(L,g,γ_p), a≥max(1,(K+J)/(L−B))이면 aW+Y+Z는 초기 가중합의 exp(−Bt)배 이하이다. 마지막 부등식 결합을 Lean이 증명했다. PDE 적분과 고유값 논증은 별도 해석이다.

## 항암·면역 병용 모형에서 순간 최적 투여량의 세 구간 · `optimal-chemo-immunotherapy-scheduling-hybrid-260911213`

[Optimal chemo-immunotherapy scheduling: A hybrid QPSO-SQP approach with Michaelis-Menten pharmacodynamics](https://arxiv.org/abs/2609.11213) · [원문](https://arxiv.org/src/2609.11213) · [OpenAlex 인용 0회](https://openalex.org/W7160173116)

stationarity_partials, convexity_proof, prop:pointwise_minimizers and affine comparison.

Both channels at every fixed time, arbitrary switching potentials, positive exposure weights, bounded nonnegative inputs, both ties, zero width, uniqueness, strict Legendre test and singular affine case. Pointwise minimization as stated, separate from trajectory optimization.

투여량에 비례하는 비용이 양수이면 포화 반응의 두 채널에서 순간 최적값이 세 구간으로 나뉘는가?

두 문턱과 내부해를 포함한 점별 최소화 공식을 재검증했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/SaturatedChannels.lean) 범위는 비용 차이 항등식, 두 문턱, 내부 해의 유일성과 이차미분 부호, 아핀 비교이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-chemo-immunotherapy-scheduling-hybrid-260911213/verify.py) 범위는 일차·이차미분, 두 채널 분리와 문턱 양쪽 사례이다.

상태와 공변수를 고정하면 두 채널은 각자 H(x)=ax+φx/(1+x)를 [0,M]에서 최소화한다. a>0, M≥0이다. y를 임의의 허용 경쟁점으로 잡으면
(H(y)−H(x))(1+x)(1+y)=a(1+x)(y−x)²+(y−x)[a(1+x)²+φ].
첫 항은 다른 점에서 엄격히 양수다. φ≥−a이면 x=0, φ≤−a(1+M)²이면 x=M에서 두 번째 항이 비음수다. 사이에서는 x=√(−φ/a)−1이 열린 구간에 있고 두 번째 항이 0이다. H″(x)=−2φ/(1+x)³>0이다. 두 문턱의 등호도 유일성이 유지된다. M=0이면 두 규칙은 같은 점을 낸다.

이 비교는 φ의 부호와 관계없이 성립한다. 채널별 차를 더하면 유일한 쌍의 전역 점별 최소성이 따른다. 연속인 전환량이 열린 중간 범위에 있으면 그 주변 구간에서도 내부 공식을 쓰며 일정한 전환량이면 일정한 내부해도 가능하다. 아핀 비교식에서는 기울기가 양수면 0, 음수면 M, 영이면 전 구간 동률이다. 영 기울기가 한 점에서 생기는 것만으로 특이 구간을 뜻하지 않는다. 원문 명제의 부호와 경계는 일치한다. 전 시간 궤적의 전역 최적성이나 수치 탐색법의 수렴성은 이 점별 명제에 포함되지 않는다.
