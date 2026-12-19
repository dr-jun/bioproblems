# Track B 21 · 종양 동역학과 치료 최적화

각 항목은 공개 질문과 원문 수식을 기준으로 검토했다. 수학 모형의 성질을 다루며, 치료 지침이나 환자별 효과에 대한 결론은 제시하지 않는다. 완전 반증은 명시한 보편 명제에만 적용한다.

판정 기준은 각 ID에 처음 등록된 질문과 연결된 원문 정리다. 본문 식 번호와 오식 지적은 링크한 arXiv 소스에 한정한다. 저널 최종본까지 동일하다고 전제하지 않는다. 아래 분석에서 함수공간의 정리와 적분, 극한 및 안정성 논증은 별도 수학 논증이다. Lean 파일과 인증서의 범위는 각 항목 끝에 표시한다. 인용 수는 연결된 OpenAlex 서지 레코드 기준이다.

## FreeHorizonTumourCost · 종양 치료 기간과 약물 농도의 동시 최적화

[optimal-control-treatment-time-diffuse-160800488](https://arxiv.org/abs/1608.00488) · 종양 치료 기간과 약물 농도의 동시 최적화 · OCProblem, Assumptions A1–A4 and regularityU, time derivative theorem, FONC:u and FONC:tau · [OpenAlex](https://openalex.org/W2483737390) 인용 90회

**verified** · 닫힌 종료 구간에 대해 존재와 두 일차 필요조건을 재검증했다.

세포독성 약물의 농도와 종료 시각을 함께 고를 때 어느 조건이 필요한가? 고정 기간 전체의 약물 비용은 치료 종료 시각을 바꿔도 변하지 않는다. 종료 뒤 최적 농도는 0이다. 원문의 중간 미분식과 문제 표시의 열린 구간 표기에 각각 반례가 있다.

**Scope fixed before proof**  Original relaxed moving window r>0, fixed horizon control cost, admissible box, free stopping time in [0,T]. Keep stated regularity for existence and for each first variation, the pre-zero extension, endpoint signs and adjoint elimination. Distinguish the introductory unrelaxed objective.

**존재.** (P) 다음의 정의와 존재 정리가 명시한 [0,T]를 쓴다. 음의 시간에서는 상태를 초기값으로 두고, 목표 φΩ도 창 전체에서 주어진 것으로 해석한다. A1의 양의 시간 자료만 주면 음의 시간 비용은 정의되지 않으므로 존재에는 임의의 고정 L² 연장, 미분에는 regularityU의 H¹ 연장이 필요하다. 열린 구간 표기를 그대로 적용하면 양의 βT와 βu만 남길 때 u=0, τ↓0의 하한 0이 달성되지 않는다.

원문의 상태 정리와 균일 추정, 선형화 및 수반계의 해 정리를 사용한다. A1–A4에서 최소화열의 u는 약한 별 수렴 부분열을 가지며 0≤u≤1은 보존된다. τ는 닫힌 구간에서 부분열 극한을 갖는다. φ,σ의 공간 H² 및 H¹ 상계와 시간 도함수의 L² 상계로 각 시각 값은 L²에서 상대콤팩트하고 시간에 대해 균등 1/2 Hölder 연속이다. 따라서 C([0,T],L²)에서 강수렴한다. H²의 공간 L∞ 포함과 A4로 Ψ′도 L² 강수렴하고 h(φ)u의 약한 극한은 강수렴과 u의 일양 유계성으로 결정된다. 약한 상태식과 초기값을 통과시켜 유일성을 적용한다. 제곱 오차는 L¹ 수렴하고 창 지시함수는 끝점 이외에서 수렴한다. 고정 구간의 제어 노름은 약한 하반연속이므로 최솟값을 얻는다.

**변분.** Q(t)=‖φ(t)−φQ(t)‖², H(t)=βΩ‖φ(t)−φΩ(t)‖²+βS∫Ω(1+φ(t))라 두면 시간 도함수는 βT+βQ Q(τ)/2+[H(τ)−H(τ−r)]/(2r)이다. 연속인 피적분 함수의 원시함수를 미분한 식이며 τ=0,T에서는 안쪽 도함수다. 최솟점에서 차례로 ≥0, ≤0이고 내부에서는 0이다. 중간 시간미분 정리의 βu‖u(τ)‖²/2는 고정 상한 T와 양립하지 않는다. 단위 부피와 T=1, u=1, βT=βu=1, 나머지 가중치 0에서 도함수는 1이며 인쇄식은 3/2다. 최종 FONC:tau는 올바르다. 도입부의 상한 τ인 비완화 비용은 별개다.

제어 방향 w=v−u에서 초기 변분과 음의 시각 변분은 0이다. 선형화식에 p,rₐ를 곱해 [0,τ]에서 적분한다. 시간 경계는 초기 변분과 두 종단값이 0이어서 사라진다. 무유속 조건으로 ∫p Δ(AΨ″Φ−BΔΦ)=∫Φ(AΨ″q−BΔq), q=Δp다. 반응항의 Φ 계수는 h′[(Pσ−A₀−αu)p−Cσrₐ], Σ 계수는 Ph p−(Ch+B₀)rₐ다. 여기서 A₀,B₀는 세포 소실과 영양 공급 계수다. 수반식 대입 후 추적비용의 상태 변분은 −∫αh p w만 남는다. p를 τ 이후 0으로 연장하면 ∫(βu u−αhp)(v−u)≥0이다. 지시함수로 국소화하거나 사영 자체를 v로 택하면 u=clip(αhp/βu) a.e.이고 τ=0도 포함한다. 이는 일차 필요조건이며 전역 유일성을 주장하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/FreeHorizonTumourCost.lean)**  이동 창의 도함수, 고정 비용 반례, 열린 구간의 실패, 두 끝과 내부의 변분 부호, 닫힌 상자로의 유일한 사영을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/optimal-control-treatment-time-diffuse-160800488/verify.py)**  고정 비용과 두 끝점의 차, 음의 시각 연장, 선형화된 두 성분의 전치 및 입력 부호를 확인했다.

## NonlocalTherapyFeasibility · 방사선과 약물의 복합 치료에 최적해가 존재할 조건

[optimal-distributed-control-viscous-non-230408867](https://arxiv.org/abs/2304.08867) · 방사선과 약물의 복합 치료에 최적해가 존재할 조건 · CP, C1–C4, ass:coeff through ass:fc0, ass:j2 through ass:initial2, thm:excont, thm:optcond · [OpenAlex](https://openalex.org/W4389054143) 인용 12회

**disproved** · 가정만으로는 허용되는 치료 자체가 존재하지 않을 수 있다.

공간별로 방사선과 약물을 조절하는 문제의 가정은 최적해의 존재를 보장하는가? 최소 투여량이 시간에 따른 제어 노름 상한과 충돌하는 적법한 자료를 구성했다. 허용 집합이 비지 않는 경우의 조건부 최적성은 유지된다.

**Scope fixed before proof**  Full constrained CP with H¹ bound M, pointwise boxes for u and v, all printed structural and data hypotheses, C1–C4, target tracking, optimal existence and conditional first-order inequality. Do not assume nonemptiness without checking it.

**반례.** 단위 부피의 매끄러운 3차원 공, T=1, A=B=τ=1, χ=0, J=0, F₁(s)=s²/2, l=∞, F₂=0, P=ℎ=1 및 단위 이동도를 쓴다. J의 두 적분 상계는 0이고 F″=1이므로 c₀=1>χ²이며 양 끝에서 F′는 요구한 무한대 극한을 갖는다. 두 초기장과 목표들은 0, 분리 반경은 1, 가중치는 αu=1 이외 모두 0으로 둔다. C1–C4에서 u의 상자는 [1,2], v는 [0,1], M′=2이며 별도의 H¹ 한도 M=1/2이다. 각 자료는 유계이고 두 상자는 모두 올바르게 정렬돼 있다. C3의 일양 상한은 상자에서 바로 따른다.

m=∫u≥1, e=∫u²≥m², v₁=∫|∂tu|²≥0이므로 e+v₁≤1/4일 수 없다. 따라서 어떤 상태도 생성하기 이전에 (CP)의 최솟값 달성 정리가 실패한다. 상수 하한 L≥0과 상한 U≥L이라면 정확히 M≥L√(|Ω|T)일 때 가능하며 상수 L이 등호를 달성한다. 일반 자료에는 두 허용 집합이 비지 않는다는 가정이 필요하다.

**보정.** 이 가정하에서 원문의 강한 해 균일 추정으로 최소화열에서 u를 H¹ 약수렴 및 L∞ 약한 별 수렴, v를 L∞ 약한 별 수렴시킨다. 볼록 닫힌 제약은 보존된다. 상태 φ,σ는 각각 H²,H¹ 공간 상계와 시간 연속성 추정으로 C([0,T],L²) 강수렴한다. 균일 분리로 F′가 Lipschitz이고, J의 적분 상계로 합성곱도 L² 연속이다. 따라서 상태식의 계수와 약수렴 항의 곱을 통과시키고 비용 하반연속성을 적용한다. 조건부 일차식은 원문의 선형화와 수반계 해를 사용하면 입력이 −ℎδu, δv이므로 ∫[(αu u−ℎp)δu+(βv v+r)δv]≥0이다. J의 대칭성으로 합성곱이 전치 때 보존되고 시간 적분의 종단항은 추적 목표의 미분과 상쇄된다. H¹ 제한을 제외한 점별 사영으로 바꿀 수 없다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/NonlocalTherapyFeasibility.lean)**  정규화한 에너지 모순, 일정한 하한에서의 정확한 가능 조건, 경계 달성과 두 변분의 결합을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/optimal-distributed-control-viscous-non-230408867/verify.py)**  제어 에너지의 제곱 분해, 퍼텐셜 강제성, 비용 미분과 두 입력 부호를 확인했다.

## TumourImmuneInvasion · 종양이 사라진 상태의 안정성 경계와 공존 조건

[computational-oncology-chemotaxis-driven-tum-260703813](https://arxiv.org/abs/2607.03813) · 종양이 사라진 상태의 안정성 경계와 공존 조건 · nondim-model, nondim-noflux, thm:tumour-free-threshold, prop:coexistence-equilibria · [OpenAlex](https://openalex.org/W7167583904) 인용 16회

**disproved** · 선형 침입 경계는 맞지만 세 성분이 모두 양수라는 공존 존재 명제는 반례가 있다.

무종양 평형의 선형 안정성은 어디서 바뀌며 균일한 양의 공존 상태는 언제 생기는가? 신호의 두 생성률이 모두 0이면 스칼라 방정식에 내부 근이 있어도 신호 농도는 0이다. 이 경우를 포함한 필요충분조건을 구했다.

**Scope fixed before proof**  Smooth bounded domain, no flux, positive diffusions, δ and ℓ positive, remaining coefficients nonnegative. Resolve all Neumann modes, equality, attraction interpretation, coexistence equation including zero production and all roots in (0,1).

원문의 성분별 Neumann 경계에서 −Δ의 고유값 q≥0마다 변수 순서를 u,w,v로 놓으면 선형 행렬이 하삼각이다. 대각은 1−σ₀/δ−d₁q, −ℓ−d₃q, −δ−d₂q이고 주화성은 (v,w) 성분에만 ξσ₀q/δ를 더한다. 상수 모드가 있어 선형 지수 안정은 정확히 σ₀>δ다. 무한 모드에 대해서도 유한 차수의 삼각 Duhamel 전개에서 각 항은 상수배 (1+t+tq)² exp(−min dᵢ·qt) exp(−min{σ₀/δ−1,δ,ℓ}t)로 제어된다. 작은 지수 감소율을 택하면 q에 균일하다. σ₀<δ이면 상수 모드가 자라고 등호에서는 0 고유값이 남는다. 등호를 비선형 불안정으로 해석할 수 없다. 예컨대 모든 선택 계수를 0으로 두고 v=1,w=0이면 균일 u는 u₀/(1+t u₀)로 감소한다.

공존은 u∈(0,1), v=1−u, N=u[α+γ(1−u)], w=N/ℓ, P=(σ₀−(δ+βu)(1−u))(ℓ+N)+σ₁N=0 및 α+γ>0과 동치다. ℓ+N>0이므로 허근이 없다. P는 항등적으로 0일 수 없다. 두 끝이 모두 0이라면 σ₀=δ>0 및 σ₀(ℓ+α)+σ₁α=0이 모순이다. 모든 근을 세려면 끝점 인수를 전부 나누고 gcd(P,P′)로 중복도를 제거한 다항식에 Sturm 부호변화 차를 적용한다. 상수는 0개로 처리한다. 이는 끝점, 중근, 차수 감소도 처리한다. σ₀<δ, F(1)>0이면 내부 근이 존재한다. 그러나 δ=ℓ=dᵢ=1, σ₀=1/2, 나머지 0에서 F(1)=1/2, u=1/2이지만 w=0이다. 원문 공존 정의 w>0과 모순된다. α+γ>0을 추가하면 존재 명제가 복원된다. 반증 대상은 이 존재 분기이며 선형 안정성 정리가 아니다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumourImmuneInvasion.lean)**  모드별 임계값과 등호, 분모 제거, 중간값 정리, 무생성 반례와 엄격한 양성 조건을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/computational-oncology-chemotaxis-driven-tum-260703813/verify.py)**  세 고유값의 인수분해, 4차 이하 다항식, 두 내부 근 예시와 중립점 궤적을 확인했다.

## StochasticTumourVariations · 불확실한 종양 성장에서 두 치료 제어의 최적 조건

[optimal-control-stochastic-phase-field-190800306](https://arxiv.org/abs/1908.00306) · 불확실한 종양 성장에서 두 치료 제어의 최적 조건 · Equations eq:1–eq:init, th:4–th:9, lin1–lin3, ad1–ad3 · [OpenAlex](https://openalex.org/W2966254017) 인용 19회

**partial** · 최적쌍에서도 인쇄된 약한 수반식이 일차 조건을 깨뜨리는 반례를 얻었다.

무작위성이 있는 종양 모형에서 최적 제어의 존재와 두 약물의 일차 조건은 무엇인가? 종단 오차 항을 복원해도 두 번째 독립 잡음에서 오는 변동을 첫 잡음만으로 표현할 수 없다.

**Scope fixed before proof**  A1–A7 and all strengthened control assumptions. Separate relaxed existence from the necessary condition for strict admissible adapted optima. Preserve nutrient coupling, stochastic integrals, admissibility filtration, both tracking terms and all allowed zero costs.

**엄격 최적쌍.** 단위 부피 매끈한 공, T=1, A1 상수 모두 1, ψ(s)=s²/2, h는 −1에서 0, 1에서 1로 매끄럽게 연결해 밖에서 상수인 함수다. G=ℋ=0, 초기 (3,0), 표준 독립 브라운 운동 둘이 생성하는 여과, p=6,q=12 및 r=30을 쓴다. 초기값은 모든 요구 적분 조건을 만족한다. β₂=β₄=β₅=1, 나머지 0, φT=1로 둔다. 모든 허용 제어에 대해 σ≥0이며 (σ−1−u)h≥−1−u이다. 무유속 상태식에 1을 시험해 각 경로의 평균 종단 오차 e≥1−U≥0을 얻는다. U,W는 각각 시공간에서 u,w의 평균이다. Jensen 부등식으로 비용은 E[(e²+U²+W²)/2]≥1/4이다. u=1/2, w=0이면 φ=3−3t/2, σ=0이고 하한을 달성한다.

th:8의 적분식 ad1에는 미분식에 있던 종단항이 없다. 적힌 대로면 0 수반해가 가능해 th:9에서 비교 제어 (0,0)의 좌변은 −1/4이다. 우변에 ∫π(T)ζ를 복원하면 π=1/2, ρ=(1−exp(2(t−1)))/4로 두 방향 변분이 모두 비음수가 된다.

**독립적인 장애.** 같은 상태, β₁=1, 다른 가중치 0, φQ(t)=φ(t)+W₂(t)를 취하면 L⁶ 자료이며 h′=0이다. ad1에 상수 1을 시험하고 t=0에서 W₂(1)을 곱해 평균한다. 초기 적응 변수와 W₁ 적분은 직교하나 강제항은 −∫₀¹s ds=−1/2다. 이 경우 종단항은 원래 0이다. 따라서 첫 방정식에도 W₂ 적분이 필요하다. 실제 공간 평균 해는 π(t)=−(1−t)W₂(t)이며 W₂ 계수는 −(1−t)다. 두 수반식 모두 전체 여과에 대한 마팅게일 표현이 필요하다. 0 가중치에서는 비용으로 나누는 사영 대신 변분 부등식이 남는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/StochasticTumourVariations.lean)**  평균 비용의 전역 하한, 최솟점, 잘못된 변분 부호와 보정, 직교성과 분산의 모순을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/optimal-control-stochastic-phase-field-190800306/verify.py)**  제곱 완성, 균일 해, 종단 오차 미분, 보정 수반해 및 잡음 공분산의 대수식을 검증했다.

**남은 필수 분기**  전체 무작위 자료에서 완화 최적해 존재와 두 잡음을 모두 쓰는 보정 수반계의 정칙성 및 쌍대성은 남아 있다.

## PhenotypeLimitSupport · 종양 세포의 형질 분포와 면역 반응의 장기 거동

[phenotype-structured-tumour-immune-response-230105473](https://arxiv.org/abs/2301.05473) · 종양 세포의 형질 분포와 면역 반응의 장기 거동 · Asymptotic analysis, H4, H3, H2 and H2-tilde, thm_pricnipal, thm_secondary, conclusions · [OpenAlex](https://openalex.org/W4316096538) 인용 10회

**partial** · 약한 극한이 존재하면 소멸할 수 없음을 보였고 형질 선택과 지속 진동이 함께 일어나는 예를 구했다.

치료가 없을 때 종양 형질 분포는 언제 한 점에 모이고 언제 진동하는가? 형질이 하나로 모여도 종양의 총량은 안정된 주기로 진동할 수 있다.

**Scope fixed before proof**  Both innate and adaptive positive continuous kernels. Separate conditional weak-limit characterizations under unique maximizers from the explicit question on convergence versus oscillation, the zero limit and numerical regime claims.

**조건부 극한.** H4,H3에서 n의 약한 극한 질량을 R이라 두면 χ(y)는 연속 커널족의 콤팩트성과 질량 유계성으로 균일 수렴한다. p는 극한 χ에 ±ε를 더한 로지스틱 비교식 사이에 끼워 χ∞/k₂로 수렴한다. χ∞=0일 때도 위에서 ε/k₂로 누를 수 있다. ℓ은 감쇠율이 k₁ 이상인 선형 방정식이므로 ℓ∞=χ∞/[k₂(νR+k₁)]로 균일 수렴한다. R=0이면 이 두 극한이 0이고 결국 모든 성장률이 min r/2 이상이어서 양의 초기 질량과 모순이다. R>0일 때 극한 성장률의 양의 부분은 어떤 열린 구간에서도 존재할 수 없다. 존재하면 그 구간 질량이 발산한다. 음인 점의 근방에서는 질량이 사라진다. 따라서 최대는 0이고 H2 또는 H2-tilde로 지지집합은 유일한 최대점 x*다. χ∞=Rω(x*,y), R=maxₓ[(r−μ∫Ψℓ∞)/d]를 얻는다. Ψ(x,y)=ψ(y)로 놓으면 선천 면역 식이 된다.

**진동하는 예.** d=ω=Ψ=k₂=1, ν=k₁=1/2, μ=m, r=1+m−εx이고 ε>0은 작다. 양의 균일 초기 밀도와 y에 무관한 L=ℓ, P=p를 쓴다. 정규화한 형질 밀도는 exp(−εtx)에 비례하고 δ₀로 수렴한다. R′=R(1+m−R−mL−ε Eₜ[x]), L′=P−(1+R)L/2, P′=P(R−P)다. 0≤ε Eₜ[x]≤ε이고 0으로 간다. 마지막 교란을 지운 극한계의 (1,1,1)에서 다항식은 (z+1)³−m(z−1)/2이다. m=4에서 −3,±i, 실수부 속도 1/10, 인증서 정규화에서 첫 계수 −9/52이다. Hopf 정리에 따라 m>4에 충분히 가까우면 양의 영역에 쌍곡적 끌개 주기궤도가 있다.

그 궤도 위 초기 총량을 택한다. 안정한 횡단 선형계에 대해 앞으로의 기본행렬 제곱을 적분한 주기적 양의 정부호 행렬로 이차함수 V를 만들면 작은 관에서 V′≤−aV+b√V ε Eₜ[x]이다. 이는 선형항의 −|y|²과 고차 나머지 O(|y|³)를 흡수한 결과다. 충분히 작은 ε에서 관 경계는 안쪽을 향하고 √V의 비교식으로 궤도까지 거리가 0으로 간다. 위상 속도는 1에 수렴하므로 모든 위상을 반복 통과한다. R이 상수라면 L,P도 상수여야 하므로 총량은 수렴하지 않는다. 정확한 유한시각 주기성까지 요구하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PhenotypeLimitSupport.lean)**  평형식과 성장률 부등식, 유일한 최고점, 지수 감쇠 및 특성다항식 분해를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/phenotype-structured-tumour-immune-response-230105473/verify.py)**  평형의 야코비 행렬, 고유값 횡단 속도, 비선형 진동의 첫 리아푸노프 계수와 형질별 비율을 검증했다.

**남은 필수 분기**  일반 양의 커널과 초기자료를 수렴 영역과 진동 영역으로 분류하는 문제 및 원문 수치 사례의 장기 극한은 남아 있다.

## PersisterSpectralChoice · 가역적 약물 내성에서 저농도·간헐 전략이 유리한 조건

[sharp-transitions-optimal-therapy-261100295](https://arxiv.org/abs/2611.00295) · 가역적 약물 내성에서 저농도·간헐 전략이 유리한 조건 · Results, Methods: long-run growth, Supplementary Note 1, eq:cphicurve · [OpenAlex](https://openalex.org/W7225164520) 인용 0회

**verified** · 짧은 주기 극한에서 개인별 최적 전략을 구분하는 필요충분 판정식을 도출했다.

내성으로의 전환과 복귀를 약물이 바꿀 때 저농도 또는 간헐 전략이 최대 농도보다 유리한 조건은 무엇인가? 같은 평균 살상 효과에서도 약물에 대한 두 전환율의 반응에 따라 유리한 전략이 바뀐다. 두 효과가 반대여도 판정할 수 있다.

**Scope fixed before proof**  Long-run growth of the two-state system in the short-cycle limit, continuous and intermittent schedules, finite dose cap and infinite-dose limits, Hill-scale ordering, including combined changes. Keep alternative switching laws, tie boundaries and distinguish finite-cycle or virtual-cohort extrapolations.

**전체 판정.** 질문의 목표는 eq:sigmapulsed의 개별 장기 성장률이다. 용량 단위를 사멸 반응의 절반 농도로 정하고 c∈[10⁻³,10³], f∈[0,1]로 둔다. L,T는 두 순성장률, m,n은 기저 전환율이다. d=Δd₀ c/(1+c), u=Δμ c/(kμ+c), v=Δν c/(kν+c)로 두면 평균 행렬은 A=L−df−m−uf, B=m+uf, C=n−vf, D=T−n+vf 순이다. 비대각 성분은 비음수다. 고유값 공식에서 σ≤z의 필요충분조건은
1. 2z≥A+D
2. P=(df−a)(n−b−vf)−b(m+uf)≥0, a=L−z, b=T−z

이다. 두 조건 모두 엄격하게 하면 σ<z가 된다. 중근 및 C=0도 제곱 전 첫 조건으로 처리된다. 평균 행렬은 각 주기 행렬 지수의 곱에서 1차항을 합하고 유계한 2차 오차가 고정 시간에서 0으로 가는 극한이다.

**유한 절차.** z를 최대 농도 연속 치료 값으로 정하면 엄격한 두 부등식을 만족하는 전략의 존재만으로 그 치료의 열등성을 판정한다. 최적 전략 자체는 다음과 같이 전부 구한다. 각 c에서 첫 조건으로 f 구간을 자른다. 일차계수가 0이면 전체 또는 공집합이다. P는 −dv f²+[d(n−b)+av−bu]f−a(n−b)−bm이다. 닫힌 구간의 최대는 양 끝과 dv>0일 때 내부 꼭짓점 중에서 얻는다. dv=0이면 선형 또는 상수다. 열린 끝을 가진 엄격 비교에서는 상한이 양수이고 구간이 비지 않아야 한다. f=1, 0<f<1, f=0 및 c의 양 끝과 내부를 각각 제한하면 각 전략의 우월성과 동률이 모두 판정된다.

각 분기에서 양의 분모를 지우고 0인 계수는 나누기 전에 분리한다. 남는 c,z 다항식들에 원통형 대수 분해를 적용한다. 즉 z축 위로 계수와 판별식, 부분결과식을 투영하여 근과 사이 구간으로 나누고, 각 셀 위에서 c의 실근과 사이를 차례로 올려 부호 조건을 검사한다. 완전히 사라지는 다항식은 해당 셀에서 0으로 취급하는 완전한 실폐체 양화소거를 사용한다. 이로써 허용 z의 사영은 [z*,∞)이고 연속성과 콤팩트성으로 왼쪽 끝이 포함된다. z*에서 원래의 두 부등식을 풀면 최적 집합 전체다. 대수적 입력에서는 유한 정확 알고리즘, 자유 실수 모수에는 준대수적 판정이다. 단일 k=1 경계만으로 전략을 단정할 필요가 없다.

**이유와 한계.** 기저값 L=.04,T=.001,m=.00004,n=.0004,Δd₀=.08에서는 최대 농도 연속에서 L−d<T이고 유한 Hill 전환에서 C>0이므로 최솟값은 T 미만이다. 따라서 최적점은 L−df<z*<T이다. 이는 양의 두 전환율에서 큰 고유값이 두 행합 사이에 엄격하게 놓이기 때문이다. 같은 x=fc/(1+c)를 유지하면 전환 변화량은 Δ·x(1+c)/(k+c)이다. 큰 고유값은 이 영역에서 두 변화량에 대해 증가한다. 실제로 P의 각 변화량에 대한 미분은 −b, −(df−a)이고 큰 근에서 ∂zP>0이다. 따라서 두 활성 k가 모두 1 이상이면 가능한 가장 작은 c=max(10⁻³,x/(1−x)), 둘 다 1 이하면 최대 c를 택하면 된다. 전부 1이면 같은 x가 동률이다. 혼합 부호에서는 위의 준위 판정을 쓴다. v=0이면 P는 선형이고 b>0에서 P(0)<0이므로 준위 z*를 달성한 동일 c에서 f=1도 최적이다. 엄격한 개선이 불가능하므로 이때 f=1만 가능하다.

c→∞에서는 y=c/(1+c)로 바꾸어 y=1을 포함하면 유한 Hill 법칙은 연속이고 같은 절차가 적용된다. 끝점만 최적이면 유한 농도에서는 하한이다. 양의 c에서 균일 유도는 k→0, 선형 유도는 Δ/k를 고정한 k→∞다. 선형 법칙도 비음수 전환율이 유지되는 원래 유한 창에서 같은 부등식을 쓴다. 연속 최대 치료와 비교하는 두 검증 예는 최적점의 근삿값을 대입하지 않고 두 성장률 사이의 유리수 준위를 찾는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PersisterSpectralChoice.lean)**  최대 고유값의 준위 조건, 판별식의 이차식화, 꼭짓점과 척도 순서, 동일 효과 곡선을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/sharp-transitions-optimal-therapy-261100295/verify.py)**  평균 행렬식, 곡선과 극한, 저농도 및 간헐 방식이 최대 농도 연속 방식보다 엄격히 작은 두 예를 유리수로 검증했다.

개별 최적화에 대한 독립적인 판정법이다. 모수 분포에 대한 로그 평균 목적식 eq:optproblem, 재발시각 및 유한 주기 효과는 다른 목적함수다. 가상 코호트의 수치 순위를 재현했다는 주장은 하지 않는다.

## AcidResistanceEquilibria · 종양의 산성 환경과 내성 세포의 전환

[evolutionary-dynamics-acid-resistance-tumors-251105546](https://arxiv.org/abs/2511.05546) · 종양의 산성 환경과 내성 세포의 전환 · eq:model through eq:avgdeath, equilibria and numerical simulations, regimes A and B · [OpenAlex](https://openalex.org/W7125815663) 인용 0회

**partial** · 원문의 고가소성 격자 한 점에서 안정한 양의 평형이 적어도 두 개임을 보였다.

산의 제거 속도와 세포 보호 효과를 바꾸면 내성 비율이 급변하는가? 내성 전환이 빠른 경우에도 같은 제거율·보호율에서 서로 다른 장기 상태가 가능하다. 한 초기값으로 그린 곡선과 전체 평형 집합은 구별해야 한다.

**Scope fixed before proof**  Nonnegative tumour density, resistant fraction [0,1], acidity at least one, stress switching and reversal. Audit interior and tumour-free equilibria, local stability, both plasticity regimes, one- and two-parameter sweeps and the conjectured absence of folds.

**전환식과 경계.** μ,ν>0이면 S=ν/(1−x)−μ/x의 우변이 (0,1)에서 −∞부터 +∞까지 엄격히 증가한다. B=μ+ν−S라 놓으면 x=2μ/[B+√((S+μ−ν)²+4μν)]이다. 판별식은 B²+4μS이며 S≤0이면 B>0, S>0이면 근호가 |B|보다 크다. 따라서 S=0도 포함한다. 원문의 S로 나눈 양의 근호 공식은 S=−1, μ=ν=1일 때 (3+√5)/2>1이다. 실제 표의 h=1에서도 S<0이다. 소멸점은 h=1,n=0이고 고유값은 −√(B²+4μS), −γ₀, r−D다. 등호에서는 선형화만으로 안정성을 단정할 수 없다. h,x를 외부에서 고정한 로지스틱 식의 양의 극한은 1−D/r이다. r=D이면 n=n₀/(1+rn₀t)이다. h=1,n>0은 본래 계에서 불변이 아니다.

**전환이 없는 방향.** ν=0, x=1에서는 N(h)=1−(1−φ)dS(h)/r이고
α(1+β)Kg N(1+ηN)=γ₀(h−1)(Kg+h)
이다. 원문의 N(1−N)은 맞지 않는다. h=2, Kg=1, h₅₀=2, α=1, β=0, η=1/4, dmax=2, r=1, φ=1/2, γ₀=3/16이면 N=1/2인 실제 해이며 r>dmax도 필요하지 않다. N(1)>0이 정확한 조건이다. N 양수 구간의 왼쪽에서 좌변이 양수이며 우변은 0이다. 오른쪽에서 N이 0으로 가거나 우변이 발산한다. 좌변은 비증가, 우변은 엄격히 증가하므로 유일하다. φ=1이면 N=1도 허용한다. h,n 블록의 대각은 음수이고 비대각은 각각 양수와 비양수이므로 안정하다. 횡단 고유값은 −S(h)−μ(h)여서 그 부호가 음수면 안정, 양수면 불안정이다.

**검증된 다중 평형.** ν>0에서는 위 유일근 x(h)와 N=1−(1−φx)dS/r를 대입하고 N>0,h>1만 취한다. 논문 표의 m=2.5를 사용했다. 본문 중 m=2라는 다른 기재와 혼합하지 않았다. 아래 수는 반올림한 h이며 각 행에서 첫째와 셋째는 국소 점근 안정, 둘째는 불안정하다.

|조건|μ₀|φ|γ₀|세 평형의 h|
|---|---|---|---|---|
|A|.00005|.70|.018+.020·45/49|2.177217, 2.807650, 2.924997|
|B의 원문 격자|.0008|.30+.68·22/49|.018+.020·45/49|2.430869, 2.598845, 2.821016|
|B의 표 범위 확장|.0008|.95|.055|2.158447, 2.394802, 2.667091|

지수함수는 양의 40차 Taylor 합에 다음 항 두 배를 더해 상계를 구하고 제곱근은 정수 제곱근으로 감싼다. 양 끝의 산 생성 잔차 부호가 반대인 각 구간을 16회 이분했다. 각 구간 전체에서 x,N∈(0,1)이고 특성식 λ³+Aλ²+Bλ+C의 A,B,C,AB−C가 모두 양수이거나 C<0이다. 후자이면 양의 실근이 있다. B 격자의 두 안정 내성률은 약 .455와 .958이다. 이 결과는 고가소성 전체 영역의 단일 안정 평형 해석을 배제한다. 고정 φ=.95, γ₀∈[.018,.038]의 단일 곡선을 직접 반증하는 데 확장 행을 쓸 수 없다. 별도로 B의 두 시계열 종점 표기값에서는 h 오차 ±.1, x,n 오차 ±.001을 허용해도 산 변화율이 양수다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/AcidResistanceEquilibria.lean)**  내성률의 유일성, 소멸점 부호, 양의 밀도식과 산 균형식, 세 근의 존재에 쓰는 중간값 정리 및 원식 반례를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/evolutionary-dynamics-acid-resistance-tumors-251105546/verify.py)**  정확한 유리수 구간으로 세 조건의 평형 아홉 개를 각각 포함하는 서로 다른 구간을 구하고 야코비 삼차식의 안정·불안정 부호와 보고된 상태의 잔차를 검증했다.

**남은 필수 분기**  두 지수 기재에 따른 전체 분기 곡선, 중립 고유값에서의 비선형 안정성 및 지정 초기조건이 선택하는 가지의 전역 판정이 남았다.
