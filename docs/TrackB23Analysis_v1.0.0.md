# Track B 23 · 약물 노출과 세포 집단 모형

각 항목은 공개 질문과 원문 수식을 기준으로 검토했다. 수학 모형의 성질을 다루며, 치료 지침이나 환자별 효과에 대한 결론은 제시하지 않는다. 완전 반증은 명시한 보편 명제에만 적용한다.

판정은 공개 질문과 명시된 수학 모형에 한정한다. 형식증명과 검산의 범위는 각 절에 적었다. 적분, 미분방정식의 해, 극한, 표본 해석 및 문헌의 자료 적합성은 별도 논증이다. 수치 재현은 증명으로 집계하지 않았다.

## RegimenPeakOrdering · 여러 투여 일정의 독성 순위와 목표값 선택

[bayesian-dose-regimen-assessment-early-201111480](https://arxiv.org/abs/2011.11480) · 여러 투여 일정의 독성 순위와 목표값 선택 · Sections 2–3, logitmodel, bayesian_hierarchical, dose-regimen toxicity model and final selection · [OpenAlex](https://openalex.org/W3110351514) 인용 26회

**verified** · 두 독성 모형에서 모든 모수에 걸친 일정별 위험 순위의 필요충분조건과 목표에 가장 가까운 일정 전체를 구했다.

개인별 약효 경로의 분포로 투여 일정별 독성 위험과 목표 확률에 가장 가까운 일정을 어떻게 결정하는가? 약효 최댓값의 분포가 교차하면 투여량이나 평균 반응만으로는 일정을 순서대로 세울 수 없다.

**Scope fixed before proof**  All K finite schedules, positive reference and endpoint peaks, PK/PD random effects as fitted, both shared-threshold and logistic DRtox, stopped observations, integration, dose ordering, ties, uncertainty in fitted probabilities. Distinguish trial estimation from true population identification.

**주어진 모형에서의 위험.** 각 개인과 일정 k에 대해 중단 전이 아니라 원래 예정한 전체 PD 경로의 양의 최댓값 Mₖ를 예측에 쓴다. 제시된 추정법대로 고정된 PK/PD 추정치와 새 환자의 무작위 효과 법칙을 쓴다. Xₖ=log Mₖ, 기준값 c>0에서 로지스틱 모형의 연결함수는 h(x)=σ(β₀+β₁(x−log c)), β₁>0이고, 계층 모형은 h(x)=Φ((x−log c−μ)/τ), τ>0이다. 계층 모형은 한 환자가 임계값 하나를 공유하므로 누적 사건은 임계값이 지금까지의 로그 최댓값 이하인 사건이다. 순차 관찰의 최초 사건 확률은 갱신 전후 누적확률 차이며, 새 기록이 없으면 0이다. 첫 관찰 전 누적확률은 0, 최종 무사건 확률은 1에서 마지막 누적값을 뺀 값이다. 연속 분포에서 등호 확률은 0이다. 퇴화 임계값 τ=0을 별도 허용하면 등호도 사건에 포함한다. 로지스틱 관찰은 논문이 사용한 실제 투여 구간의 최대와 이진 결과를 쓰며 최초 사건별 확률을 따로 가정하지 않는다.

**순위 정리.** 고정된 모수에서 위험은 E h(Xₖ)다. 두 일정 i,j에 대해 모든 허용 모수에서 i의 위험이 j 이하일 필요충분조건은 모든 실수 t에서 P(Xᵢ>t)≤P(Xⱼ>t)이다. 실제로 h는 증가하고 양 끝 극한이 0과 1이므로 h(x)=∫₋∞ˣ h′(t)dt를 기댓값에 넣고 비음수 적분의 순서를 교환하면 충분하다. 역으로 두 연결함수 모두 임의의 중심 t에서 기울기를 무한히 키워 계단함수에 접근할 수 있다. 둘의 공통 연속점에서는 유계 수렴으로 꼬리 부등식을 얻고, 가산 개 이하의 불연속점은 오른쪽 극한으로 채운다. 어느 한 점에서 엄격한 순서가 성립하고 전체가 같은 방향이면 우연속성과 h′>0으로 위험도 엄격하게 정렬된다. 말단 최댓값이 1 또는 9로 반반인 일정과 항상 4인 일정은 h=mx/(1+mx)를 양의 원래 척도에 적용할 때 m=1과 1/100에서 순위가 반대다. 이 예는 기전이 지정되지 않은 일반 모형에서의 예이며 특정 약물의 측정 자료가 아니다.

**예측과 선택.** 공통 모수 사후법칙에 적분하면 pₖ=E_θ E_X h_θ(Xₖ)다. 따라서 보편 순위는 혼합 뒤에도 보존된다. 고정된 혼합에 대한 순위는 위 꼬리 차에 혼합 도함수를 곱한 적분의 부호로 정확히 정한다. 목표 δ에 대해 모든 j에서 (pᵢ−pⱼ)(pᵢ+pⱼ−2δ)≤0인 i만, 그리고 그 전부가 해이다. 이는 유한한 비어 있지 않은 후보군에서 항상 존재하며 같은 위험, 중점 및 목표가 범위 밖인 경우를 포함한다. 보고된 계산 절차에서는 p를 논문의 교차 평균으로 교체하면 된다.

독립 모수 표본 n개와 별도 독립 환자 표본 m개를 전부 교차한 평균의 분산은 A/n+B/m+C/(nm)이다. 함수에서 전체 평균을 뺀 뒤 각 인수별 조건부 평균 성분과 잔차로 나누면 서로 직교하고 잔차는 한 인수를 고정해도 평균이 0이다. 따라서 A,B,C는 각 성분의 분산이고 서로 다른 쌍의 잔차 공분산이 사라진다. 합은 1/4 이하이므로 K개 일정에서 최대 오차가 ε 이상일 확률은 K/(4 min(n,m) ε²) 이하이다. 오차가 ε 이하일 때 추정한 최선과 차선의 목표 거리 차가 2ε보다 크면 유일한 선택이 보존된다. 이 보장은 독립 표본용으로 상관된 사후 연쇄나 PK 적합 오차에는 그대로 적용되지 않는다. 미관찰 환자들의 참 위험은 유한 표본에서 유일하게 복원되지 않는다. 예컨대 동일한 양의 피크와 유한한 로지스틱 절편 두 개는 모든 유한 이진 표본에 양의 확률을 주면서 위험은 다르다. 여기서 해결한 것은 주어진 법칙에서의 순위와 논문의 추정·선택 문제다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/RegimenPeakOrdering.lean)**  공유 임계값에서 최초 사건의 분해, 로지스틱 순서 역전, 유한 후보군 최적점과 동점, 근사 오차의 충분 간격을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/bayesian-dose-regimen-assessment-early-201111480/verify.py)**  목표값 차이, 누적확률, 순위 역전 유리수 예와 교차 표본 분산의 산술을 대조했다.

## GastricExchangeDelay · 위 조직의 두 약물 저장 구획과 약효 지연

[physiologically-based-pharmacokinetic-s110950151787y](https://doi.org/10.1007/s11095-015-1787-y) · 위 조직의 두 약물 저장 구획과 약효 지연 · Fig. 2, Eqs. (1)–(9), fitted rates and response profile · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=26350104) 인용 7회

**verified** · 인쇄된 저장 구획의 물질수지 오류를 찾아 양쪽 모형의 지연과 총량을 분리했다.

위 조직의 두 저장 구획이 관측 농도와 약효 지연에 각각 어떤 역할을 하는가? 보정 모형은 위 전체 농도와 약효를 결정하는 농도의 시간차를 설명한다. 이상적인 연속 자료에서 두 구획을 구별할 조건도 구했다.

**Scope fixed before proof**  Both the printed and mass-balanced PK equations, concentrations versus amounts, fitted positive rates, dose response, total versus precursor observation, delay, identifiability and interpretation of the measured pharmacodynamic response.

**수지.** V=Vₑ, q=Qₜ/V, g=f_b PSinf/V, b=f_u PSeff/V_T, k=kass, l=kdis이고 X=V_T C_T, Y=V_d C_d다. 모두 양의 모수다. 식 (3)∼(5)는 Cₑ′=qC₁−(q+g)Cₑ+bX/V, X′=gVCₑ−(b+k)X+lY, Y′=kX−dY로 적을 수 있다. 인쇄식 d=k에서는 총량 VCₑ+X+Y의 변화율이 Qₜ(C₁−Cₑ)+(l−k)Y이다. 표의 값과 Y=1에서 −0.00002715만큼 추가로 빠진다. 외부 유출 항을 새로 가정하지 않는 한 내부 교환의 소실계수는 d=l이어야 한다. 식 (6)의 V_d/V_T=k/l과 평형에서 C_T=C_d도 이때 일치한다. k=l이면 차이가 없다.

**두 구획의 효과.** 두 식 모두 영 초기량과 비음수 동맥 입력에서 양성을 보존한다. 행렬의 비대각 성분이 비음수이기 때문이다. 보정식과 표의 인쇄식은 무입력에서 총량이 감소하고 그 도함수가 계속 0이려면 Cₑ=X=Y=0이므로 점근적으로 안정하다. 일반 인쇄식도 q b+(q+g)(k−l)>0일 때에만 안정하다. 실제로 행렬의 음수에 대한 1차, 2차 선도 주소행렬식이 양수이고 대각 유사변환으로 실대칭 삼대각행렬이 된다. 마지막 행렬식은 k[q b+(q+g)(k−l)]이다. 0이면 중립 방향, 음수면 양의 성장 모드가 있다.

라플라스 변수 s에 대해 D=(s+q+g)[(s+b+k)(s+d)−lk]−gb(s+d)이다. 입력 C₁에 대한 X와 Y의 전달함수는 각각 gVq(s+d)/D와 gVqk/D다. 따라서 Y는 X에 k exp(−dt)를 합성곱한 값이다. 안정한 경우 0이 아닌 유한 일차 모멘트의 투입에서 Y의 면적은 X의 k/d배, 평균 시간은 X보다 1/d 늦다. 위 전체 농도는 (X+Y)/Vstomach이고 보정 시 면적의 입력 대비 비는 gV/(bV_T)다. 약효에는 X/V_T만 직접 들어간다. 이 양성 선형계에서 같은 파형을 배수로 투입하면 X와 Y도 그 배수로 변한다.

**식별성.** 보정식에서 전체량 전달함수를 H라 할 때 gVq/H=s²+(q+g+b)s+qb−bk+bk(k+l−q)/(s+k+l)이다. 알려진 q,g,V와 절대량으로 변환된 이상적인 전체 곡선으로부터 일차항으로 b, 상수항으로 k, 잔여항의 1/s 계수로 l이 순서대로 유일하다. 잔여항이 사라지는 경우에도 k+l=q다. Vstomach로 V_T와 V_d를 복원한다. 인쇄식 자체에서는 A=k(b+l−k)라 놓으면 같은 나눗셈의 몫이 s²+(q+g+b)s+qb−A이고 잔여항은 [A(2k−q−g)+gbk]/(s+2k)다. 따라서 b와 A를 먼저 구한다. 잔여항이 있으면 극점에서 2k를 읽고, 상쇄 시 k=A(q+g)/(2A+gb)다. 이때 분모가 0이라면 A=−gb/2이고 잔여항의 분자가 gb(q+g)/2>0이어서 모순이다. 끝으로 l=A/k−b+k다. 이는 각각의 고정된 구조에서 성립하며 어느 구조가 실험에 맞는지를 자동으로 판정하지 않는다.

**반응.** I=IC₅₀, a=kout I/(I+C_T), R₀=kin/kout일 때 R−R₀=∫₀ᵗ exp(−∫ᵥᵗ a) R₀(kout−a(v))dv이다. 따라서 양의 노출 후 기저치보다 높고 고용량에서 더 높다. 소실 뒤에는 a→kout이므로 기저치로 복귀한다. C_T가 처음 최대가 되기까지 증가하면 그 시점에도 R은 순간 평형 R₀(1+C_T/I)보다 작다. 이는 초기 평형과 순간 평형의 차를 적분하면 따른다. 더 일반적으로 C_T의 전역 최대까지 R은 그 최대에 대응하는 순간 평형에 도달하지 못한다. 반응의 변화는 지연되며 사후 최대 시각은 경로에 의존한다.

**별도 수치 대조.** 표 I의 반올림 값, 혈중 이중 지수율을 합 k₁+k₂+CLtot/V₁, 곱 k₂CLtot/V₁인 두 근으로 두고, 원문 입력 1850/302 및 V_T=.133을 썼다. 초기 약물량은 0, 반응은 기저치다. Radau 적분의 상대 오차 설정을 10⁻⁸과 10⁻¹¹로 바꿨을 때 보정식 120분 C_T는 약 1.7303 μM, C_d는 0.00411 μM, 반응은 기저치의 1.3356배였다. 논문의 관측치 1.31배와 차이가 있다. 48시간 위 전체 농도는 인쇄식 0.00333, 보정식 0.00360 μM다. 이는 식이 규정하는 두 구획의 역할을 푼 것으로 희소 자료의 추정 오차나 실제 사용된 소프트웨어 내부 식을 확정하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/GastricExchangeDelay.lean)**  인쇄식과 보정식의 총량, 표의 수치 반례, 저장량 비, 역함수 계수의 유일성 및 약효 증가 부호를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/physiologically-based-pharmacokinetic-s110950151787y/verify.py)**  세 구획 전달함수, 극점 상쇄 예외, 면적과 평균 체류시간, 원문 수치의 수지를 검산했다.

## DiscreteChemoSchedule · 알약 수와 휴약일을 반영한 항암 병용 최적화

[combination-chemotherapy-optimization-discrete-211102000](https://arxiv.org/abs/2111.02000) · 알약 수와 휴약일을 반영한 항암 병용 최적화 · exactForwardSingleStage, MILP, stoMILP, moreEffectiveConc and nestedEulerApprox · [OpenAlex](https://openalex.org/W3210568124) 인용 6회

**partial** · 확률 제약 두 곳의 부호가 달라 한 버전은 수술 가능 크기를 보장하지 못한다.

알약 수와 휴약일 제약이 있는 결정론·확률 모형을 어떻게 최적화하며 이산 근사 오차는 언제 보장되는가? 보정한 제약과 실제 총량 제약의 차이를 구분하고 두 이산 모형의 전역 해법과 오차 경계를 제시했다.

**Scope fixed before proof**  All finite drugs, cell types and scenarios, dose quantization, breaks, white-cell and chance constraints, feasibility and global optimality, concentration and population stability, equality cases, Euler error and relation to the continuous model.

**확률 제약.** pᵢ는 시나리오 내 초기 비율, S는 수술 가능 총량이다. 원문의 chanceSurgery.1은 성공 지시자가 1일 때 Pᵢ≤log S+log pᵢ를 요구하므로 Nᵢ≤Spᵢ이고 합도 S 이하다. 반면 최종 stoMILP에는 뺄셈이 있어 Nᵢpᵢ≤S가 된다. 한 시나리오만 있고 S=100, 세포형 둘의 초기량과 수용량이 각각 60이면 무투여에서 두 로그 상태는 매 단계 log 60이다. 백혈구도 생성과 자연 소실이 균형이고 최소 허용치 이상인 이력으로 둔다. 농도와 정제 수는 0, 휴약과 투여 상한을 모두 만족하는 비음수 일정이다. 최종식은 성공 확률 1을 허용하나 총량은 120이다. 초기량을 수용량보다 엄격히 작게 요구해도 초기 60, 수용량 80, 0<hΛ≤1에서 각 양은 60과 80 사이이므로 같은 반례가 된다. 원래 덧셈식으로 고쳐도 총량 조건의 충분조건이다. 예컨대 비중이 반반인데 말기량 80,20이면 총량은 허용되지만 50씩의 할당을 위반한다. 초기 비중 0인 유형은 로그 정의역에서 빠지며 유입이 없으면 따로 0으로 둔다. 실패 지시자일 때도 큰 상수는 실제 로그 상한 Uᵢ에 대해 max(0,Uᵢ−log(Spᵢ)) 이상으로 정해야 제약이 완전히 풀린다.

**유한 이산 해법.** 원문의 두 선형 혼합정수 모형 각각에서 상한과 정제 단위로 정수 범위를 자르고 휴약, 유효 농도 구간, 백혈구 격자 및 시나리오 성공 지시자를 모두 분기한다. 최소 휴약 길이와 빈도 조건, 확률 합이 맞는 경우만 남긴다. 각 분기에서 농도와 로그 세포 수는 투입량 및 유효 농도의 아핀 함수다. 백혈구에 대해서는 선택한 선형화의 모든 부등식을 포함한다. 잔여 다면체에서 선형 목적값의 최솟값을 구해 분기 간 최소를 택한다. 공집합이면 불가능, 동점이면 모든 최적 면의 합집합이 해다. 선형 목적함수의 아래 유계성은 유한 기간과 투여 상한에서 따른다. 이 절차는 주어진 계수를 정확히 비교할 때 두 이산 모형의 전역 해를 주며, 합산 로그의 최소화가 총량 최소화와 같다고 가정하지 않는다. McCormick 완화에서 단위 정사각형의 중점은 곱 0도 허용하지만 실제 곱은 1/4이다.

**안정성과 오차.** 연속 입력에서는 용적 V, 소실률 ξ의 농도 해가 ∫₀ᵗ exp(−ξ(t−s))u(s)/V ds이고, 로그 세포 수는 일차 선형식이므로 적분인자로 유일하다. 이산 투입은 구간량으로 사용한다. 두 오차의 동차 승수는 1−hξ와 1−hΛ다. 크기가 1 미만이면 기하급수 합으로 유계 입력에 유계이고, 경계 +1의 상수 입력과 −1의 교대 입력은 선형 발산을 허용한다. 단조 비교에는 더 강한 hΛ≤1이 필요하다. 등호에서 마지막 갱신 전의 차이는 지워진다. 초과하면 두 단계의 첫 투여 우위를 다음 승수가 역전시킬 수 있다.

원문 중첩 Euler 정리의 두 번 미분 가능한 해에서 두 번째 도함수 상한 α와 Lipschitz 상수 L을 쓰면 첫 오차는 Z=hα_z(exp(L_g T)−1)/(2L_g) 이하다. 다음 오차는 e₊≤(1+hL_f)e+hL_f Z+h²α_y/2이므로 (Z+hα_y/(2L_f))(exp(L_f T)−1) 이하다. 이는 초깃값 오차 0에서 Taylor 나머지와 기하합으로 따르며 L=0에서는 해당 지수 차분 몫을 T로 연장한다. 늦은 백혈구 반응과 불연속 입력, 제약 경계의 실행 가능성까지 자동으로 보장하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/DiscreteChemoSchedule.lean)**  모든 유한 세포형에서 합산 상한, 부호 반례와 역의 반례, 안정 영역과 모든 단계의 농도 우위 비교를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/combination-chemotherapy-optimization-discrete-211102000/verify.py)**  동역학 차분식, 누적 오차, 로그 상한 변환과 쌍선형 완화의 차이를 검산했다.

**남은 필수 분기**  원래 연속 제약과 지연 백혈구 식에 대해 이산 최적해의 실행 가능성과 전역 최적값 수렴은 남아 있다.

## DepotTwoStageControl · 전립선암 모형에서 약물 방출 시점과 억제 유지

[optimal-dynamic-control-approach-multi-nalpcbi1006087](https://doi.org/10.1371/journal.pcbi.1006087) · 전립선암 모형에서 약물 방출 시점과 억제 유지 · Eqs. (1)–(7), Table 1, free switching time and 280-day maintenance · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=29672523) 인용 9회

**partial** · 호르몬 농도를 제곱해도 방출률의 순간 최적점은 유일하지 않을 수 있다.

초기 상승 상한과 투여량을 지키면서 억제 도달 시간을 줄이고 이후 280일간 억제를 유지할 수 있는가? 체내 총량, 억제 목표에 도달할 최소 시간, 두 단계의 경계 조건을 구분했다.

**Scope fixed before proof**  Full depot/central/peripheral/receptor/hormone equations, phase linkage, positivity, initial flare and continuous maintenance, strict versus closed constraints, first hitting time and quadratic objective, existence and uniqueness.

**질량과 두 단계.** 표 1의 약물 네 변수는 더했을 때 총량 도함수가 −CL C_TRP/V_c다. 표기는 농도와 양을 혼용하므로 이 수지는 표시된 식 그대로를 양으로 읽었을 때 적용한다. 농도 표기를 쓰면 각 양을 부피로 나누고 결합식의 농도 단위도 일치시켜야 한다. 비음수 방출률에서 D는 초기량에서 누적 방출량을 뺀 값이다. 나머지 세 약물 상태는 비대각 성분이 비음수인 선형계다. A=AGN, B=BGN이라 할 때 자극 항의 증가분은 B/[(1+A+B)(1+A)]로 비음수이다. R_T=0에서 수용체 도함수는 0이고 R_T(2−R_T)≤1이므로 유계성과 비음수성이 따른다.

**시간 하한.** T=TST, d=k_DT, i=k_in이면 T′≥i−dT다. T₀>1/2일 때 i/d≥1/2이면 유한 시간 도달이 불가능하다. i/d<1/2이면 도달 시간은 log((T₀−i/d)/(1/2−i/d))/d 이상이다. 도달 시 미분 가능한 경로에는 k_ST R_T(A+B)/(1+A+B)+i≤d/2가 필요하다. 두 단계는 전 상태가 이어져야 하므로 유지 구간 시작점까지 T<1/2를 요구하는 대안은 등호에 모순이다. 원래 표의 닫힌 조건에서는 유지 비용이 0 이상 70 이하다.

**유일성 점검.** 저장소와 중앙 구획의 수반값을 각각 y,x라 하면 순간 해밀토니안의 방출률 항은 (x−y)u다. T²은 상태 비용이다. 같은 수반값이면 서로 다른 허용 방출률도 모두 같은 값을 준다. 구간 [0,b]에서 계수 양수면 0, 음수면 b, 0이면 전 구간이 최소다. 유한 상한이 없는 경우 음의 계수에서 순간 하한은 −∞다. 이 반례는 제곱 상태 비용만으로 엄격한 볼록성과 유일해를 얻는 추론에 관한 것이다. 전 경로의 서로 다른 두 전역 최적해를 구성한 것은 아니다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/DepotTwoStageControl.lean)**  방출률에 대한 아핀 비교와 동점, 두 단계의 경계 모순, 수용체 자극 차이, 도달 불가능 조건과 총량 상쇄를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/optimal-dynamic-control-approach-multi-nalpcbi1006087/verify.py)**  피드백, 약물 수지, 제어 이차도함수, 비교해와 유지 비용 범위를 검산했다.

**남은 필수 분기**  상승 제한을 포함한 최초 도달의 충분조건과 그 상태에서 280일 유지 비용을 최소화하는 전체 경로는 미해결이다.

## CheckpointRelaxation · 면역치료 두 종류의 병용 일정 최적화

[optimal-control-combination-immunotherapy-vi-jtbi2024111951](https://doi.org/10.1016/j.jtbi.2024.111951) · 면역치료 두 종류의 병용 일정 최적화 · Eqs. (1)–(7) and paragraph following (7), objective, bounds, days 7–50 and virtual cohort · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=39307417) 인용 2회

**partial** · 일정의 평균 면역 효과를 단일 투여 수준으로 바꾸면 비용과 누적량이 모두 늘 수 있다.

종양량과 두 면역치료의 비용을 함께 줄이는 허용 일정을 어떻게 찾는가? 평균화가 안전한 영역을 구하고 종양이 마지막에 더 커지지 않기 위한 면역세포 누적량의 하한을 제시했다.

**Scope fixed before proof**  Nonnegative states and positive model rates, measurable box controls, both nonlinear and affine effects, free terminal state, existence and global optimization including switching, specific weights, bounds, virtual cohort and schedule comparison. Include Eq. (7) integral limits 15 and 30 and C(50) ≤ C(7) in the constrained example.

**허용 경계.** 양의 초기 C와 K=Cmax에서 C는 양수이고 B=max(C(0),K) 이하이다. 비음수 T,M은 경계에서 음으로 나가지 않는다. M′≤s_M B−d_M M이고 T′≤α_T+s_T BT−d_T T이므로 모든 유한 시점에서 균일한 상한이 있다. 이에 따라 유계 가측 제어마다 해가 유일하게 존재한다. 첫 7일은 무처리로 두어 C(7)을 정한다. [7,50]에서 I=∫C, J=∫T라 하면 log(C(50)/C(7))=λ_C(43−I/K)−ηJ다. 따라서 말기 제약은 λ_C(43K−I)≤ηKJ와 동치다. J의 상한 U를 위 선형 비교식에서 얻으면 I≥43K−ηKU/λ_C이다. C(7)=0인 별도 경계에서는 C가 계속 0이므로 비용 최소 제어는 거의 어디서나 0이다.

**비선형 효과.** 고정된 상태에서 a=ρ(T+ϵ_C C)T, v=1/[1+a(1−u₁)]다. a=0이면 이 제어는 그 시점의 동역학에 기여하지 않는다. a>0에서 역함수 U(v)=(1+a−1/v)/a이며 (U²)″=[6−4(1+a)v]/(a²v⁴)다. 따라서 3a b₁≤1+a이면 전체 허용 구간에서 효과에 대한 제곱 비용은 볼록하다. 누적량 비용 U 자체는 오목하므로 별도로 보존해야 한다. a=4에서 같은 시간 동안 1/2와 4/5를 섞으면 효과 평균은 4/9이고 이를 한 수준으로 실현하려면 11/16이 필요하다. 이는 평균 13/20보다 크고 제곱 비용도 177/6400만큼 더 든다. 이는 상태를 고정한 점별 반례다. 논문의 전체 경로에 대한 반례로 확대하지 않는다. 두 번째 제어는 아핀이므로 같은 문제가 없다.

**전역 완화.** 상태 도함수, 제곱 비용, 두 투입량을 함께 벡터로 묶고 각 시각의 허용 집합에서 확률 혼합을 허용한다. [7,50]에서 u₁≤.8, u₂≤.9, 누적량 ≤15,30과 끝점 상한을 유지한다. 이 완화에 실행 가능한 경로가 있으면 최적해가 있다. 실제로 상태와 누적값의 등연속성과 유계성으로 수렴 부분열을 취하고 시간 주변분포가 르베그 측도인 시간·제어 결합측도의 약한 극한을 취한다. 연속인 우변과 상태의 균일 수렴으로 적분 방정식이 보존되고 끝점 부등식이 닫혀 있다. 시간별 조건부 확률로 극한을 실현한다. 느슨한 제약에서는 각 시간 조각에서 유한 혼합을 시간 비율로 실현하고 균일 연속성과 Grönwall 부등식으로 경로와 비용을 근사한다. 등호에 걸친 말기 제약은 이 근사로 자동 보존되지 않는다. 누적량을 생략한 식 (3)의 경우 전 경로에서 위 곡률 조건이 맞으면 v와 u₂의 평균을 역변환하여 비용 증가 없이 같은 궤도를 얻는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/CheckpointRelaxation.lean)**  효과의 역변환, 곡률의 부호 경계, 혼합 반례와 말기 제약의 적분 부등식을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/optimal-control-combination-immunotherapy-vi-jtbi2024111951/verify.py)**  역변환의 이차도함수, 정상점 식, 종양 로그와 두 번째 제어의 선형성을 검산했다.

**남은 필수 분기**  누적량·끝점 등호에서 일반 제어 최적해의 존재, 개별 모수와 가상 집단 전체에서의 전역 비교가 남아 있다.

## ProgenitorRiskAttribution · 유방 줄기세포 분열과 유방암 위험의 원인 구분

[mathematical-links-pregnancy-associated-chan-85472can162504](https://doi.org/10.1158/0008-5472.can-16-2504) · 유방 줄기세포 분열과 유방암 위험의 원인 구분 · Mathematical model, FD1–FD3 and parity simulations · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=28360138) 인용 9회

**partial** · 분열 횟수와 발생률만으로는 우연에 귀속되는 비율이 결정되지 않는다.

세포 분열 수와 발생 위험의 상관으로 우연과 외부 요인의 기여를 얼마나 구분할 수 있는가? 원문의 분화 단계별 확률이 유효한 정확한 범위와 발생률만 관측했을 때의 귀속 한계를 분리했다.

**Scope fixed before proof**  Duct stem and progenitor populations, mutation-dependent fitness, differentiation and acquisition of self-renewal across all allowed indices, parity, menopause, fitted lifetime and timing contrasts, intrinsic versus extrinsic attribution.

**원문 전이.** z>0이고 기본 자기재생 확률 g가 (0,1]이면 γᵢ=g(1−i/(2z))이다. 변이 수 n, 변이당 추가 단계 m에 대해 0≤i≤z+nm 전체에서 확률이 유효할 필요충분조건은 nm≤z다. 끝점이 최소이기 때문이다. g=0이면 항상 0이다. 예시로 z=10, i=20은 0이고 i=21은 음수다. 이는 범위를 벗어난 외삽 예이며 저자의 실제 적합 모수 오류로 판정하지 않는다. 임신 중 추가 단계가 붙을 때에도 실제 최대 지표와 식의 분모를 대조해야 한다. 원래 z를 유지하면 최대 지표가 2z 이하여야 하고 분모까지 바꾸면 그 새 z로 판정한다. 정상 계통의 누적 세포 수는 1부터 2ᶻ까지의 기하합 2^(z+1)−1이다.

두 유형의 현재 개체 수 x,y>0과 상대 적합도 w에서 대칭 분열의 전진과 후진 확률 비는 w다. 교체 대상에서 선택한 개체를 제외해도 공통 인수가 소거된다. 적합도 w=fmutⁿ인 두 유형 간 새 돌연변이가 없는 구간에서는 고정확률이 w=1이면 x/(x+y), 그 밖이면 (1−w^(−x))/(1−w^(−x−y))다. 이는 흡수 경계 0과 1을 주고 이웃한 두 값의 차가 1/w배가 되는 차분식의 유일해다. 자기반복과 비대칭 분열로 대기시간이 달라져도 상대 전이비가 같은 조건에서 성립한다.

**관측만으로 가능한 결론.** 동일한 분열 수 층의 여러 집단에서 발생률 pⱼ<1만 주어지고 공통 우연 사건 확률 a와 그 사건이 없을 때 다른 원인 확률 bⱼ로 나누면 pⱼ=a+(1−a)bⱼ다. 가능한 a의 정확한 구간은 [0,min pⱼ]이며 bⱼ=(pⱼ−a)/(1−a)가 모두를 실현한다. 모든 p가 1이면 a=1도 허용된다. 분열 수마다 이 분해를 달리해도 관측한 상관은 바뀌지 않는다. 예시 기저 위험 .10과 논문 모형의 상대위험 .86,.73을 조합한 가상 자료에는 a=0과 .073 모두 맞는다. .10은 실측값이 아니다. 이 분해는 관측만의 한계로 고정된 기전 모형 안에서 두 모수 세트가 같다는 뜻은 아니다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/ProgenitorRiskAttribution.lean)**  분화 단계 전체의 확률 범위, 세포 수 기하합과 Moran 선택비, 동일 발생률의 원인 분해 구간을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/mathematical-links-pregnancy-associated-chan-85472can162504/verify.py)**  마지막 단계 확률, 적합도와 계통 크기, 같은 세 상대위험을 주는 두 분해를 검산했다.

**남은 필수 분기**  임신과 폐경의 전환 시점, 다중 변이 및 줄기세포와 전구세포의 전체 경로로부터 생애 위험과 노출별 효과를 동시에 식별하는 문제는 남아 있다.
