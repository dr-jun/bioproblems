# Track B 22 · 치료 반응과 세포 집단의 동역학

각 항목은 공개 질문과 원문 수식을 기준으로 검토했다. 수학 모형의 성질을 다루며, 치료 지침이나 환자별 효과에 대한 결론은 제시하지 않는다. 완전 반증은 명시한 보편 명제에만 적용한다.

원문의 식과 질문을 보존한 모형 감사다. 각 절 끝에서 두 종류의 기계 검증을 명시한다. 함수공간의 콤팩트성, 미분방정식의 비교, 점근 거동과 수치표 해석은 별도 논증이다. 반례의 대상은 인용한 소스 판본의 명시된 수학 명제다.

## OrganoidPatternSpectrum · 항암 처리 전후 오가노이드의 공간 무늬 형성

[treatment-induced-shrinking-tumour-aggregate-200712454](https://arxiv.org/abs/2007.12454) · 항암 처리 전후 오가노이드의 공간 무늬 형성 · P1 and P2, nondimensional second phase, both pattern theorems and stability appendix · [OpenAlex](https://openalex.org/W3044297966) 인용 5회

**disproved** · 소모가 양수일 때 논문이 가정한 양의 균일 평형은 존재하지 않는다.

약물을 소모하는 종양 오가노이드의 균일 평형에서 공간 무늬가 생기는 조건은 무엇인가? 소모가 0인 처리 단계와 처리 전 단계에서는 실제 공간에서 허용되는 파수까지 고려한 필요충분조건을 구했다.

**Scope fixed before proof**  Fixed smooth no-flux domain, both phases, all nonnegative consumption rates, discrete eigenvalues, homogeneous equilibrium, neutral modes, critical sensitivity, positive and zero proliferation. Distinguish nonlinear simulation from linear instability.

**소모가 있는 단계.** 원문 P2의 mMₜ=ΔM−δ₀w에 무유속 조건을 적용하면 m d∫M/dt=−δ₀∫w다. m,δ₀,w*>0이면 제시된 상수 상태 (w*,w*,Mₛ)는 정지할 수 없다. 더 강하게 모든 비음수 정상해에서 w=0이고 c도 0이다. 예컨대 m=.01, δ₀=.01, w*=1, 수용 한도 2이면 균일 M의 도함수가 −1이다. 정상점 기준의 두 번째 정리는 소모가 허용되는 원래 식에서 성립하지 않는다. δ₀=0으로 둔 원문 수치 예에는 이 반례를 적용하지 않는다.

**보정 정리.** P1에서는 (D,r,s,θ)=(1,r₀,Aφ₁,1), 소모가 없는 P2에서는 (D₂,r̃₀,Bφ₂,θ)로 쓴다. 양의 수용 평형과 증식률 0에서 지정한 균일 밀도를 기준으로 한다. 계수가 곱해지는 평형 기울기가 0이어서 계수 미분항은 사라진다. −Δ의 Neumann 고유값 q에 대한 2×2 블록 행은 (−(Dq+r)/θ,sq/θ)와 (1/ζ,−(q+1)/ζ)다. P2의 약물 모드는 −q/m이고 q=0에서는 총량 보존에 따른 중립 성분이다. 같은 평균을 고정하면 이 방향이 빠진다. D>0, r≥0에서 q>0 블록의 대각합은 음수이므로 양의 성장률이 있는 정확한 조건은

s > min_{q>0, q∈spec(−Δ)} [D+r+Dq+r/q].

최솟값은 이산 스펙트럼이 무한대로 발산하므로 달성된다. 등호는 중립, 작은 값은 비상수 모드 감쇠다. q=0 블록의 고유값은 −r/θ와 −1/ζ이다. r=0은 별도 영방향을 갖는다. φ=0이면 s=0이라 불안정 모드가 없다. 연속 q에서 완전제곱으로 얻는 하한은 (√D+√r)²이며 r>0이면 q=√(r/D)에서 달성된다. r=0이면 q↓0의 하한이다. 열린 불안정 대역은 Dq²+(D+r−s)q+r의 두 근 사이이다.

**감사.** P1의 세 번째 부등식에 fᵤ=−r,g_c=−1,gᵤ=1을 넣으면 −1/ζ−r−s/ζ>0을 요구해 불가능하다. D=r=1, s=5, 길이 π의 구간에서는 q=1이 실제로 성장한다. 길이 π/2에서는 q≥4라 모두 감쇠한다. 연속 임계 초과만으로는 충분하지 않다. P2 근호 안에는 같은 반응 미분에서 나온 r̃₀가 들어간다. 이는 선형 성장 판정이며 비선형 정상 무늬로의 수렴 주장은 아니다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/OrganoidPatternSpectrum.lean)**  약물 잔차의 부호, 연속 및 이산 모드의 임계조건과 부호 오류, 유한 영역 반례를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/treatment-induced-shrinking-tumour-aggregate-200712454/verify.py)**  세 모드 특성식, 완전제곱 분해, 중립 모드와 증식률 0의 식을 검증했다.

## NeutrophilFixedInfusion · 호중구와 종양의 상호작용을 고려한 두 주입 방식

[optimal-regulation-tumour-associated-neutrop-1098rsos210705](https://doi.org/10.1098/rsos.210705) · 호중구와 종양의 상호작용을 고려한 두 주입 방식 · Equations (2.2)–(2.9), treatments I–IV and timing windows · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=35127110) 인용 19회

**verified** · 네 가지 고정 주입 구간 문제 모두에서 전역 최적해의 존재와 최적값을 오차 한계 안에서 구하는 방법을 보였다.

총 투여량이 정해진 두 약물로 종양 부피와 주입 비용의 합을 어떻게 최소화하는가? 정해진 투여 총량과 순간 상한을 함께 유지한다. 시간 구간을 세분했을 때 놓칠 수 있는 개선 폭까지 계산할 수 있다.

**Scope fixed before proof**  Fixed finite windows, box bounds and exact integral constraints per channel, one, both or alternating controls. Include zero and saturated budgets, all four initial phenotypes, existence, global optimality and characterization beyond stationary points.

**허용 집합과 존재.** (2.2)의 순서를 L,G,C,S,I,T로 두고 고정된 각 주입 창 길이를 Hᵢ라 한다. 0≤Aᵢ≤MᵢHᵢ이면 일정 주입 Aᵢ/Hᵢ가 가능하고 적분으로 역도 따른다. 길이 0은 총량 0만 허용한다. 양 끝 총량에서는 0 또는 Mᵢ로 유일하다. 한 채널이 고정이면 그대로 주어진 외부 입력으로 둔다. 교대 방식은 각 창 밖에서 해당 조절 입력을 0으로 두며 두 비용의 종양항은 각 창의 지시함수를 더한 W로 표시한다.

원문의 양의 계수에서 모든 좌표는 0 경계에서 안을 향한다. 각 좌표의 상계로 초기값과 다음 값의 최댓값을 차례로 쓸 수 있다. L은 M₁/μL, G는 Gs/μG, S는 M₂/μS, C는 λ+λG Gmax+k₁/k₃², I는 (λS Smax+k₂/k₄²)/μ, T는 T₀다. 고정 공급은 해당 입력 한도로 대체한다. 이 상자에서 상태 우변은 유계이고 균일 Lipschitz다. 최소화열에서 제어의 약한 별 수렴과 상태의 균등 수렴 부분열을 취한다. 제어는 가법적이므로 적분 방정식이 보존되고 총량과 상자도 닫혀 있다. 이차 비용의 약한 하반연속성으로 최솟값 V가 달성된다. 네 초기 표현형 모두 이 논증에 포함된다.

**최적 제어의 복원.** 상태 우변 F의 야코비 행렬을 J라 두면 −p′=Jᵀp+W e_T, p(끝)=0이고 방향미분은 각 창의 ∫(Bᵢuᵢ+pⱼ)δuᵢ의 합이다. 여기서 j=L,S다. 가중치 Bᵢ>0에서 clip(−(pⱼ+ηᵢ)/Bᵢ,0,Mᵢ)의 적분은 ηᵢ에 연속이고 양 극한에서 전체 범위를 덮는다. 총량에 맞춘 이 함수를 비교 제어로 쓰면 원래 해와의 제곱거리 상계가 0이 된다. Bᵢ=0이면 pⱼ가 낮은 곳부터 Mᵢ로 채우고 경계 수준집합에서 잔량을 맞춘다. 이는 필요조건이다.

**전역 판정.** 전체 길이 H, 최대 칸 폭 h이고 창 경계를 포함하는 분할에서 허용 제어를 칸 평균으로 바꾼다. 적분된 입력 차이는 칸 경계에서 0이고 최대 노름으로 M h 이하이다. M은 최대 채널 한도다. 상태의 상자에서 L₀=sup‖J‖∞라 두면 Grönwall 부등식으로 상태 오차는 Mh exp(L₀H) 이하이다. 평균화는 이차 비용을 늘리지 않는다. 칸별 상수 문제의 전역 최솟값을 Vh라고 하면

0 ≤ Vh−V ≤ ‖W‖∞ H M h exp(L₀H).

매 분할의 허용 벡터는 상자와 총량 초평면의 교집합이다. 각 채널에서 한 성분을 제외하고 끝값을 배정한 뒤 나머지를 총량으로 정하면 꼭짓점을 모두 열거한다. 두 내부 성분이 있으면 총량을 보존하는 반대 섭동이 가능하기 때문이다. 꼭짓점 수 N에서 볼록결합 계수를 분모 m의 격자로 내림하고 잔차를 한 계수로 돌리면 제어 오차는 2NM/m 이하이다. 최대 오차 δ에 대한 비용 변화는 Hδ[‖W‖∞ H exp(L₀H)+ΣBᵢMᵢ] 이하이다. 유한 열거의 상태 적분도 각 상수 칸에서 우변 상계 F₀, 간격 Δ인 Euler 방법으로 오차 F₀Δ(exp(L₀H)−1)/2 이하로 만들 수 있다. 상자 밖 평가에는 좌표별 사영을 먼저 적용해 같은 Lipschitz 상계를 지킨다. 왼쪽 직사각형 비용에는 추가로 ‖W‖∞ HF₀Δ가 충분하다.

따라서 원하는 양의 오차에 대해 순서대로 h, 1/m, Δ를 줄이면 전역 하한과 실행 가능한 상한이 수렴한다. 근사 최소 제어의 약한 별 극한점은 모두 전역해이며, 임의 허용 제어의 비용이 이 공통 극한과 같을 때에만 최적이다. 이 결과는 수치 반복의 전역 수렴을 가정하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/NeutrophilFixedInfusion.lean)**  총량의 필요충분조건, 볼록 이차 비용의 최소화와 유일성, 격자 오차와 극한 판정을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/optimal-regulation-tumour-associated-neutrop-1098rsos210705/verify.py)**  여섯 상태의 수반식, 두 제어의 기울기, 종양의 상한과 평균화의 비용 감소를 검증했다.

고정 창 (2.2)–(2.9)에 대한 독립적인 전역 근사 정리다. 원문이 그림으로 제시한 개별 반복 실행의 최적성 수치를 인증한 것은 아니다.

## MarrowFeedbackCompetition · 백혈병 줄기세포와 정상 조혈세포의 경쟁

[feedback-regulation-stem-cell-acute-s1291801805612](https://doi.org/10.1186/s12918-018-0561-2) · 백혈병 줄기세포와 정상 조혈세포의 경쟁 · Eqs. (1)–(6), Table 1, P1/P2 and Fig. 10 · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=29745850) 인용 6회

**partial** · 일반 평형을 한 변수의 방정식으로 줄이고 정상 조혈 평형에 빠진 분열률 보정 인자를 찾았다.

정상 세포의 되먹임이 백혈병 세포와의 경쟁 및 안정성을 어떻게 바꾸는가? 성숙 세포가 전구세포 분열을 늦추면 같은 생산량에 필요한 전구세포 수가 달라진다.

**Scope fixed before proof**  All five populations, K1=K2=1, Z1=S and Z2=A+L, nonnegative feedback and positive rates. Include boundary, coexistence, equilibrium stability, parameter sweeps and the scope of the mechanism.

K₁=K₂=1이고 S,A,D,L,T 순이다. p=p₁(D),q=p₂(D),U=v₁(D),V=v₂(D),t=p₃₀라 둔다. D≥0마다 다음 선택을 모두 조사하면 평형을 빠짐없이 얻는다.

* S는 0 또는 2−1/p다. A=d₁D/[2(1−q)V]이다.
* L은 0 또는 2−1/t−A다. T=2(1−t)v₃₀L/d₂다.
* 음수 후보는 버리고 2(1−p)US+[q(2−A−L)−1]VA=0을 요구한다. 이 세 단계는 다섯 식을 직접 소거한 것이어서 역대입도 성립한다. 중복되는 0은 한 번만 센다. S,L>0이면 반드시 q<t다.

원문 P₂ 설명의 v₂₀은 V로 바뀌어야 한다. p₁₀=2/3,p₂₀=1/2,v₁₀=3/4,v₂₀=d₁=1, g₁=g₂=h₁=0,h₂=2,n=1에서 (1/2,1,1/2,0,0)이 실제 해다. 인쇄식은 A=1/2을 준다. 이는 표시식에 관한 반례다. 식 (6)의 모든 계수와 실제 사용한 수치 코드까지 같은 오류라고 단정하지 않는다.

순수 백혈병 평형에서 t>1/2일 때 성장 고유값은 (2p₁₀−1)v₁₀, (p₂₀/t−1)v₂₀, (1−2t)v₃₀, −d₁, −d₂다. 정상 조혈 가지에서 백혈병의 침입 고유값은 v₃₀[t(2−A)−1]이다. 따라서 이 가지와 공존 가지가 만나는 경계는 A=2−1/t다. 나머지 Table 1 값을 고정하고 v₁₀만 바꾸면 A=3/4이며 121D³+5940D²+39680D−55296=0이다. 양의 축에서 엄격히 증가하고 1.18007과 1.18008에서 부호가 각각 음과 양이다. 둘째 식으로 복원되는 v₁₀은

117(D+5)(D+6)(3D+100)/[(10−D)(D+40)(3D+35)(11D+100)]

이며 각 인수에 위 구간을 대입하면 .3398과 .3400 사이이다. Fig. 10a의 .2791은 나머지 표 값을 고정한 이 계산과 다르다. 이 경계식만으로 안정성 교환을 단정하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/MarrowFeedbackCompetition.lean)**  양의 줄기세포와 전구세포의 평형식, 누락 인자 반례와 경쟁 부호를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/feedback-regulation-stem-cell-acute-s1291801805612/verify.py)**  다섯 식을 모두 만족하는 반례, 순수 백혈병 평형의 고유값, 정상 상태의 침입 고유값, 공존식을 대조했다.

**남은 필수 분기**  나머지 고유값과 중립점의 비선형 거동, 모든 매개변수 그림에서 실제 사용한 고정값과 안정성 교환의 검증이 남았다.

## LeukaemiaPersistenceBounds · 백혈병 세포 제거와 면역세포 잔존 조건

[chemoimmunotherapy-administration-protocol-d-eutics14071396](https://doi.org/10.3390/pharmaceutics14071396) · 백혈병 세포 제거와 면역세포 잔존 조건 · Eqs. (1)–(7), (13)–(14), (23)–(25), treatment withdrawal · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=35890295) 인용 2회

**partial** · 상수 주입의 제거 조건을 등호까지 확장하고 중단 뒤 면역세포의 소멸과 잔존을 구분했다.

지속 주입에서 암세포 제거와 치료 중단 후 면역세포 잔존을 보장하는 조건은 무엇인가? 면역세포 수가 처음 증가하는지만 살피지 않고 두 세포 수의 로그 비율을 추적했다.

**Scope fixed before proof**  Live, dead, chemo and CAR-T equations, constant infusion and withdrawal, depletion and persistence including equality, biological cut-off, localizing bounds and schedule claims.

**연속식.** A,D,C,T를 각각 살아 있는 세포, 죽은 세포, 약물, 면역세포라 한다. a=αT, v=ρT, k=a−v>0, r=ρA, m=μA, c=μd, u=μT, l=u+μTC이다. A+D의 도함수는 rA(1−A/b)−cD라서 A+D는 궁극적으로 유계이다. C는 선형 감쇠, T는 음의 이차항으로 유계다. 약물식의 소모율은 두 항 모두 음수다. 따라서 C 하한의 분자는 φC−μCA Amax−μCT Tsup이다. 중간에 나오는 마지막 더하기 부호는 각각 4,1,2일 때 상한 4보다 큰 5를 준다. 음의 하한은 0으로 대체한다.

상수 주입에서 T′≥φT−lT−kT²이다. 우변의 비음수 근 U는 φT=kU²+lU를 만족한다. 식 (14)의 엄격한 조건이면 U>r/a이고 스칼라 비교로 결국 A는 지수적으로 사라진다. 등호에서도 임의 ε>0에 대해 결국 T≥r/a−ε이므로 A′≤A(aε−rA/b), limsup A≤baε/r이다. 따라서 A→0이다. 이는 매 순간의 주입률에 관한 명제며 간헐 주입의 평균에 같은 식을 적용할 수 없다. C=0인 면역 단독 연속식에서는 l=u로 둔다. 문턱 미만에서 A(0)>0인데 A→0이라 가정하면 D→0, T→U가 되어 결국 (log A)′>0이므로 모순이다. 이 논증 자체가 양의 극한의 존재를 주지는 않는다.

**치료 철회.** 원문 (23)의 조건 bm>c에서 C=0, 두 주입이 없고 A,T가 처음 양수라고 하자. D도 양의 시간에 양수다. A₀=c/m, D₀=r(bm−c)/(bm²), λ=vA₀−u이다. 정확히

(log T−(v/m)log D)′=λ−kT−vaAT/(mD).

따라서 λ<0이면 T가 지수적으로 소멸한다. λ=0에서도 ∫T가 발산하면 같은 식으로 소멸하고, 유한하면 도함수가 유계이므로 소멸한다. λ>0에서는 T의 양의 하한까지 보일 수 있다. 양수 p,q에 대해 P=A Dᵖ Tᑫ라 두면 (log P)′≥G=r(1−A/b)−mD−aT+p(mA−c)+q(vA−u−kT)이다. 원점에서도 양수가 되도록 p,q를 동시에 충분히 작게 택하여 pc+qu<r로 둔다. 그러면 원점, (b,0,0), (A₀,D₀,0)에서 G는 각각 r−pc−qu, p(mb−c)+q(vb−u), qλ로 모두 양수다. 경계 A=0에서는 원점으로 간다. T=0의 내부 거주계는 A−A₀−A₀ log(A/A₀)+D−D₀−D₀ log(D/D₀)의 도함수가 −r(A−A₀)²/b라서 거주 평형으로 간다. D=0,A T>0은 즉시 내부로 들어간다. 따라서 경계에서 출발해 계속 경계에 남는 모든 궤도의 G 시간평균은 결국 양수다. 흡수 콤팩트 집합의 각 경계점에 대해 유한 시간의 양의 누적 G 또는 내부 진입을 확보한다. 연속성과 유한 덮개로 공통 최대 시간, 양의 누적 하한 또는 양의 P 도달 하한을 얻는다. 그 사이에는 G가 아래로 유계이므로 P는 고정 비율 이상 유지된다. 경계 근방에서 이 단계를 반복하면 liminf P>0이고 유계성에 의해 liminf T>0이다. 이 증명은 상태를 1 미만에서 잘라 내는 규칙을 사용하지 않는다. T(0)=0이면 철회 뒤 그대로 0이다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/LeukaemiaPersistenceBounds.lean)**  주입 문턱의 단조성, 종양 감소 부등식, 농도 하한의 부호 반례와 보정, 철회 후 로그 미분 부등식을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/chemoimmunotherapy-administration-protocol-d-eutics14071396/verify.py)**  거주 평형과 스펙트럼, 로그 비율, 전체 세포량 항등식과 문턱의 등호를 확인했다.

**남은 필수 분기**  한 세포 미만 절단을 포함한 불연속 규칙, 개별 펄스 일정의 성패, 임계 미만에서의 양의 극한 존재가 남아 있다.

## TreatmentSplitBias · 치료 반응식에 따른 항암제와 방사선 분할의 차이

[how-mathematical-forms-chemotherapy-radiothera-251115932](https://arxiv.org/abs/2511.15932) · 치료 반응식에 따른 항암제와 방사선 분할의 차이 · eq:growth through eq:log, eq:chemo-lambda, eq:rad-lambda and schedules · [OpenAlex](https://openalex.org/W7142047948) 인용 1회

**partial** · 두 분할식에서 열린 구간의 최적점이 존재하지 않는다.

치료 효과를 나타내는 식에 따라 30일째 종양을 최소화하는 분할이 달라지는가? Norton–Simon 식은 앞선 투여에, 선형·이차 방사선 식은 뒤의 조사에 극한 최적값이 있다.

**Scope fixed before proof**  Three chemotherapy and three radiation laws, fixed total dose, all schedules, open lambda interval and endpoint limits, logistic regrowth, parameter uncertainty and sensitivity.

**Norton–Simon.** 0<V₀<K이고 k,ρ,e₂가 양수라 하자. 지수 소실과 순간 투입을 적분하면 30일의 log(V/(K−V))는 초기값에 ρ[30−e₂Σ dᵢ H(tᵢ)]를 더한 값이다. H(t)=(1−exp(−k(30−t)))/k이며 시간에 따라 엄격히 감소한다. 투여량이 순서대로 10(1−λ),5,10λ이므로 모든 허용 일정에서 λ를 절반으로 줄이면 최종 부피가 감소한다. 0<λ<1에는 최솟값이 없고 끝점을 포함하면 λ=0, 첫 두 시점은 5일과 10일이며 세 번째 허용 시점은 임의다. k=8.318에서 마지막 5일의 잔류 비율조차 exp(−41.59)여서 수치 그래프에서 평평해 보일 수 있다. 균등 분할을 엄밀한 최적점으로 읽을 수 없다.

**선형·이차 조사.** Y=K/V는 재성장 동안 1+(Y−1)exp(−ρΔ)로 변하고 조사 때 exp(E(d))배가 된다. E(d)=αd+βd², α>0,β≥0이다. R=exp(−ρ(t₂−t₁))로 두면 두 번째 조사 직후 Y는 (1−R)exp(E₂)+RY₁⁻exp(E₁+E₂)다. E(6)−E₁−E₂=72βλ(1−λ)이고 첫 항은 λ=1에서만 최대이므로 각 일정에서 마지막에 전부 집중하는 끝점이 유일한 최대다. 이때 30일의 무처리 대비 Y 증가는 (exp(E(6))−1)[exp(−ρ(30−t₂))+(Y₀−1)exp(−30ρ)]로 t₂=25일에서 최대다. 열린 구간에서는 연속성으로 하한에만 접근한다. 이는 논문의 해당 식에 대한 비교이며 실제 처방의 비교가 아니다.

**나머지 식.** 로그킬의 역수는 Y′=(e₁C−ρ)Y+ρ이고 Emax의 로짓 도함수는 ρ−e₃CK/[(m+V)(K−V)]다. PSI의 조사 직후 V는 생존계수 s에 대해 sV+(1−s)V²/K이다. 이 식들과 시간에 분산된 CDR의 효과에는 위 두 순서 비교를 그대로 적용하지 않았다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TreatmentSplitBias.lean)**  노출 가중치의 순서, 열린 구간의 개선점과 방사선 분할 손실, 역수 비교를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/how-mathematical-forms-chemotherapy-radiothera-251115932/verify.py)**  로짓과 역수 변환, 분할 차이 및 반응식의 대수 관계를 확인했다.

**남은 필수 분기**  로그킬·Emax·PSI·CDR의 전 일정 최적화와 모수 불확실성·식별성 비교가 남아 있다.

## TumourEradicationReach · 항암제 제어 모형에서 종양을 없앨 수 있는 조건

[linear-non-linear-optimal-control-icines13020315](https://doi.org/10.3390/biomedicines13020315) · 항암제 제어 모형에서 종양을 없앨 수 있는 조건 · Sections 3.1–3.3, ARX (15), Simeoni (18) and SDC (19)–(20) · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=40002728) 인용 1회

**partial** · 양의 생존 세포가 있는 비선형 모형에서는 유한 시간의 정확한 소멸이 불가능하다.

두 제어 모형에서 허용된 투여로 종양 무게를 정확히 0으로 만들 수 있는가? 선형 모형의 계수 부호와 상태 의존 행렬의 세포 번호가 원식과 다르다. 두 표기 모두 반례와 보정식을 제시했다.

**Scope fixed before proof**  ARX realization and nonlinear augmented dynamics, nonnegative bounded input, initial states, delayed day-19 start, intermittent and daily schedules, exact zero versus numerical thresholds, LQR and SDRE optimality.

**식 (15).** 앞선 무게의 계수가 aᵢ인 회귀식의 분모는 1−Σ aᵢz⁻ⁱ다. 인쇄된 관측 표준형의 첫 열 −a는 1+Σ aᵢz⁻ⁱ를 만든다. 첫 지연값 1, 다른 입력과 이력이 모두 0이면 첫 계수 −2.9653이 +2.9653으로 바뀐다. 첫 열을 +a로 놓고 B=b, C=e₁ᵀ를 유지하면 전달함수가 일치한다. 이력은 해당 실현의 상태로 변환해 초기화해야 한다.

**식 (18).** G(w)=λ₀/[1+(λ₀w/λ₁)^ψ]^(1/ψ), j=k₂/V로 두자. 약물량 q는 선형 소실과 유계 비음수 입력으로 유한 구간마다 유계다. 생존 세포 z₀(t)=z₀(0)exp(∫₀ᵗ(G(w)−jq))이고 손상 세 구획은 비음수 유입을 받는 선형 사슬이다. w′=G(w)z₀−k₁z₃≤λ₀w이므로 유한 시간 발산도 없다. 따라서 z₀(0)>0이면 지연 시작과 간헐·매일 입력 모두 w>0이다. 반대로 모든 종양 구획을 0으로 초기화하면 약물만으로는 성장하지 않는다. 양의 초기값에서 w,q가 함께 0으로 수렴하면 결국 log z₀의 기울기가 λ₀/2보다 커져 모순이다. 수치적인 소멸 판정과 정확한 영점은 다르다.

**식 (20).** 1부터 시작하는 원문 지표에서 a₂₁=(1−θ₂)jx₅일 때 a₂₅=θ₂jx₂로는 전달량 jx₅x₁이 복원되지 않는다. θ₂=x₅=x₁=1, x₂=0에서 전달량은 0과 j로 갈린다. a₂₅=θ₂jx₁로 바꾸면 항등적으로 복원된다. θ₁=θ₂=1인 보정식에서 5차 제어가능성 행렬식의 제곱은 (jx₁)⁸ k₁⁶(G+k₁)⁶이다. x₁=0 경계에서는 전 계수에 걸친 완전 제어가능성을 주장할 수 없다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumourEradicationReach.lean)**  유한 누적 성장률에서의 양성, 영 초기값, 부호와 세포 지표의 반례·보정 항등식 및 총량을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/linear-non-linear-optimal-control-icines13020315/verify.py)**  전달함수, 보정 행렬의 제어가능성 행렬식과 지수해를 대조했다.

**남은 필수 분기**  보정한 선형 및 비선형 제어기의 제약하 재현과 비용의 전역 최적성은 남아 있다.

## PersisterLineageTiming · 약물 노출 전후 암세포의 운명과 계통 다양성

[inheritable-states-shape-drug-nalpcbi1013446](https://doi.org/10.1371/journal.pcbi.1013446) · 약물 노출 전후 암세포의 운명과 계통 다양성 · Euler–Lotka Eq. (1), M0–M3, barcode Eqs. (2) and (3), lineage experiments · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=40971961) 인용 2회

**partial** · 분열 때 한 딸만 추적하면 전체 계통과 다른 잔존 세포 기댓값을 얻는다.

측정한 분열·사멸 시간과 계통 다양성으로 생존 운명의 결정 시점을 구별할 수 있는가? 두 계통의 상관은 공유 상태를 구별할 수 있으나 다양성 지표만으로 운명 결정 시점을 정할 수 없다.

**Scope fixed before proof**  Age-dependent competing events, untreated and treated kinetics, state inheritance, switching, survival/division/death and barcode readout. Include lineage correlations and quantitative comparisons.

**분기와 관측.** 식 (1)에서 일정한 분열률 b>0과 사멸률 d이면 2b/(b+d+γ)=1이므로 γ=b−d다. 이 관계는 일반적인 나이 의존 위험률에 대한 대체식이 아니다. 이제 M3에서 처리 후 사건 확률을 (사멸,분열,정지)=(a,h,c)로 쓰자. 두 유형에서 각각 (.9125,.05,.0375), (.35,.10,.55)이고 딸이 같은 유형을 유지한다. 각 사건 대기가 거의 확실히 끝난다는 조건에서 n세대 분열 계통의 기댓값은 (2h)ⁿ이다. 2h<1이므로 무한 계통의 확률은 0이고 정지 세포 기댓값은 Σ c(2h)ⁿ=c/(1−2h)로 각각 1/24, 11/16이다. 한 딸만 임의로 택해 추적하면 c/(1−h)로 각각 3/76, 11/18이다. 이는 무한 관찰 한계로 유한 촬영의 생존율과 구분된다.

**상관과 식별.** 잠재 상태의 확률이 p이고 조건부 독립인 두 가지의 결과 평균이 상태에 따라 A,B이면 공분산은 p(1−p)(A−B)²이다. 각 가지에서 독립 재추첨하면 0이다. 전환 확률 r,t인 두 상태 전이행렬은 평균 차이를 매회 1−r−t배하므로 양쪽이 독립으로 k회 전환하면 원래 공분산의 (1−r−t)^(2k)배다. 두 전이행이 같으면 한 번으로 상관이 사라진다.

식 (2)와 (3)의 정규화된 바코드 빈도와 엔트로피는 (3,3)과 (1,1)에서 같다. 더 일반적으로 독립 난수를 미리 배정해 두고 노출 시점에만 사용하거나 같은 난수를 그때 뽑으면, 관측 규칙과 이후 사건 모형이 같을 때 모든 유한 관측 나무의 법칙이 같다. 난수를 언제 정했는지의 비식별성이다. 상속 규칙이 다른 두 구체적 모형의 동등성을 뜻하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PersisterLineageTiming.lean)**  분지·단일 계보 갱신식, 공유 상태 공분산의 양성과 대칭성, 일정 위험률의 성장식을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/inheritable-states-shape-drug-nalpcbi1013446/verify.py)**  관측 방식별 정확한 확률과 모멘트를 대조했다.

**남은 필수 분기**  두 세포주의 유한 관찰 시간, 경쟁 위험률과 계통 자료에 대한 M0부터 M3까지의 정량 판별이 남아 있다.
