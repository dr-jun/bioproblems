# Track B 56 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 건선 각질세포가 피부 장벽 단백질을 다시 만드는 조건 · logical-experimental-modeling-cytokine-isci2021103451

**완전 증명**  [원문](https://doi.org/10.1016/j.isci.2021.103451) · PMC8633970, Fig 3, Methods, Tables S2/S3, original GINsim 88-node step

**등록 범위** Preserve original fixed-point dichotomy, steady marker identities and interventions. Determine asynchronous trap reachability across receptor inputs and a STAT1/VDR/FLG repair preserving all published HaCaT perturbation validations while allowing homeostasis.

기존 미해결 분기를 풀었습니다. 양의 갱신률이면 모든 초기 상태에서 유일한 종착 집합에 확률 1로 도달합니다. 488개 입력은 한 고정점에, 24개는 순환 집합에 이릅니다. 공개 실험의 기존 판정 68개를 그대로 유지하는 장벽 규칙을 제시했습니다.

**Scope and source control.** Use exactly the registered 88-node system, with nine receptors held fixed, and the standard asynchronous Markov convention: each enabled single-node update has positive transition probability, or a positive finite time-homogeneous clock rate. No assumption of equal rates is needed for absorption. The original three fixed-point proofs and their interventions remain in the record. The source XML points to the [public GINsim file](https://github.com/Eirinits/psoKC_model), Git blob 44b7bdcb181f4d42f76ce81a40ff30656a8cf16a, archive SHA-256 c2fc73b28929f32e38be34df0726023874e910316aee3d55cf0d275348259ce0. For each node we compared the disjunction of its value-1 expressions with step_88 on every assignment of the union of their parents (720 evaluations). All agreed. The S2 transcription alone differs for e.g. EGFR and PRKACA: with EP2=EP4=EP3=1 the latter gives one in S2 and zero in GINsim. At IL17R=EP2=VDR=0 the former gives zero in S2 and one in GINsim. All conclusions use the latter rules. The FLG contradiction itself is present in both.

**Global reduction.** Peel all vertices whose parents are already determined, starting with the nine fixed inputs. This feed-forward set settles almost surely in finitely many updates by induction. Its values fix the trigger T and P as displayed: TRAF6=TAK1=IKBKG=IL17R, TRAF2=RIPK1=TNFRSF1A. The only feedback block consists of I=IKBKB, B=NFKBIA, N=NFKB, A=TNFAIP3. Removing it makes the rest acyclic, as checked from the full rule graph. If V=1, B locks at 1, then N=A=0 and I=1. If P=0 then N=A=0 and I=1, B=V. Otherwise if T=1 then I=1, B=V, N=A=P∧¬V. In the sole remaining case (T,V,P)=(0,0,1) the common reachable set from the 16 starting words, in the order I,B,N,A, is

    0000 0001 0011 0100 0101 0111 1000 1010 1011 1100

Each word reaches every other and no edge leaves the set. The certificate computes the transitive closure. At equal independent node clock rates the stationary masses in that order are (7,6,4,1,2,4,8,8,8,1)/49 by direct generator balance and rank nine. This distribution applies in continuous time or with uniform node selection including null updates. The embedded chain of successful changes can have other weights. There are 3 choices of EP2/EP4 with EP3 off, 4 choices of IL22R/IFNGR and 2 of EP1, giving exactly 24 inputs without a fixed point.

**Reachability, including downstream nodes.** Hold a selected recurrent core word fixed while setting downstream nodes in topological order. This defines one full canonical state z reachable from every state: first settle the upstream set, choose a simple core path to the selected word, then sweep downstream. Unneeded updates can be skipped. No more than 75+15=90 changes are required. Thus every state reachable from z returns to it, the unique terminal communicating class is exactly Reach(z), and the ten core words are a projection, not a count of full states. If δ>0 is the smallest positive jump probability on the finite graph, the probability of not hitting z by block n is at most (1−δ⁹⁰)^n, tending to zero. A fixed initial state is already in its terminal class when it is absorbing. Continuous positive-rate clocks give the same reachability by the finite jump chain. Consequently every nonempty closed trap space consistent with the chosen inputs contains z and is hit with probability one, every incompatible or empty trap with probability zero. This also settles all minimal trap spaces since intersections of compatible closed subcubes containing z are closed. No conclusion about arbitrary unfair schedules is used.

**Repair.** Take quiet to mean the four inflammatory inputs IL17R, IL22R, IFNGR and TNFRSF1A are all false. Add the displayed alternative to the FLG rule only. FLG has no children. The repaired signal leaves all other trajectories unchanged under common independent node clocks. Under VDR and quiet, STAT1 and ERK1_2 necessarily turn off. P38 is forced on through PLCG1 and PRKCA, so changing STAT1 alone would fail. Each of the 16 remaining EP configurations reaches FLG on almost surely, and the concrete VDR-only state verifies non-vacuity even without assuming a general fixed-point result. The original rule is identically unchanged for every state with IL22R on. Fig 3 uses Th17 alone, AVX, CAL and COMBO, all retaining this input. Hence it preserves every one of the 17×4 original Boolean comparisons, including each recorded discrepancy; the control row is the reference, not a fifth perturbation. This is a constructive answer within the registered network, not an empirical claim that the added regulation occurs in skin.

**오식·해석 감사** 원문 보충표와 공개 GINsim 파일의 일부 규칙이 다릅니다. 등록된 GINsim 판본을 사용했습니다. 원래 일치한 59개와 불일치한 9개가 모두 보존됩니다. 세포 실험에서 새 규칙이 검증됐다는 뜻은 아닙니다.

**형식증명 (Lean 4)** 원래 88개 상태 변수에서 IL22R 자극 시 규칙 전체 보존, FLG 비피드백, 실제 장벽 회복 고정점과 한 단계 도달, 실패확률의 기하 상한. 기존 고정점 정리도 재검증했습니다.

**수치·기호 검증 (SymPy)** 전체 네트워크의 비순환 부분과 피드백 부분 분해, 512개 입력과 네 변수 전 상태의 종착 집합, 등속도 정상분포, 회복 입력 16종.

## 여러 오가노이드의 혈관을 지나는 유량과 압력 배분 · microfluidic-platform-integrating-functional-41467024457104

**부분 해결**  [원문](https://doi.org/10.1038/s41467-024-45710-4) · PMC10873332, Fig 1, wall shear equation IEq2 and Discussion of deposited layer

**등록 범위** Retain original flow, power and branching statements. Serial traps with coupled three-dimensional square-channel film deposition, non-Newtonian polymerization and remodeling.

시간별 수력 저항의 상하한이 주어질 때 직렬 트랩 전체에서 가능한 유량과 공통 압력 범위를 구했습니다.

For positive hydraulic branch resistances aᵢ,bᵢ in parallel at each serial stage the pressure equalities give local flows Q bᵢ/(aᵢ+bᵢ) and Q aᵢ/(aᵢ+bᵢ). The finite-increment identity proves monotonicity in both arguments for arbitrary changes, including those due to remodeling. With positive total resistance R between Rmin and Rmax obtained by evaluating all bounds at their respective endpoints, the robust interval ensuring qmin≤Q≤qmax for every independently admissible stage is exactly [qmin Rmax,qmax Rmin] for nonnegative flow targets. Necessity follows by the two simultaneous endpoint configurations and sufficiency by monotonicity. An empty interval proves infeasibility. For correlated bounds the test is sufficient and becomes exact with joint extrema. At an effective circular lumen radius r−h>0, its individual resistance scales as (r−h)⁻⁴. This produces an explicit conditional lower flow bound; it does not determine h from the square-channel coating physics.

**오식·해석 감사** 원 논문의 원형 관 전단식을 사각 관 젤 막의 생성 법칙으로 사용할 수 없습니다.

**형식증명 (Lean 4)** 두 경로 압력 일치, 유한 저항 변화식, 직렬 유량 순서와 유효 반경 감소.

**수치·기호 검증 (SymPy)** 병렬 저항의 미분 민감도, 압력 분배와 소모 전력, 막 두께에 대한 반경 4제곱 법칙.

**남은 필수 분기** 사각 유로에서 기포가 남기는 3차원 막 두께와 비뉴턴 중합·혈관 재형성의 결합 법칙.

## 대장암에서 Wnt 신호와 해당작용이 공간적으로 갈라지는 조건 · mathematical-modeling-links-wnt-252msb20167386

**부분 해결**  [원문](https://doi.org/10.15252/msb.20167386) · PMC5327728, Fig 2A–D and reaction diffusion model

**등록 범위** Full two metabolic populations, Wnt, inhibitor, nutrient, dead cells and drug-response heterogeneity, spatial and temporal regimes.

영양분과 세포 밀도가 고정된 Wnt·억제인자 계에서 공간 무늬가 자랄 수 있는 파수 구간을 정확히 구했습니다.

Write the local Jacobian of the two displayed reactions as [[a,−b],[c,−d]], using local symbols independent of the reaction constants. At a homogeneous equilibrium assume a−d<0 and D=bc−ad>0. A Laplacian eigenmode with eigenvalue −s, s≥0, has trace a−d−(Dw+Di)s<0. Hence it grows exactly when the determinant is negative. With H=aDi−dDw, k=Dw Di>0 this is equivalent to (2ks−H)²<H²−4kD. A nonempty positive continuous band exists iff H>0 and H²>4kD. Equality at a band endpoint yields a zero eigenvalue. In a bounded domain one must also intersect the open band with the actual spectrum. The two opposite switching fluxes cancel on adding the cell equations, but different diffusion and proliferation terms prevent this from closing the full linearization.

**오식·해석 감사** 그림 2의 신호 항은 해당작용 세포에, 억제인자 항은 두 세포의 합에 비례합니다. 이 차이를 유지했습니다.

**형식증명 (Lean 4)** 확산 불안정이 발생하는 연속 모드 구간과 존재의 필요충분조건, 대사 전환 항 상쇄.

**수치·기호 검증 (SymPy)** 야코비 행렬식, 대각합, 완전제곱과 두 세포 상태의 보존.

**남은 필수 분기** 세포 밀도와 영양분이 바뀌는 전체 계의 안정성, 비선형 무늬와 약물별 반응.

## 간세포의 스타틴 약물 수송과 수동 확산의 구별 · systems-biology-approach-dynamic-inter-18617520509566

**부분 해결**  [원문](https://doi.org/10.1186/1752-0509-5-66) · PMC3117731, Eqs 1–13, Fig 3, additional file 7

**등록 범위** Atorvastatin parent and metabolites, mass and kinetics, identification under multiple conditions and interindividual prediction.

선형 수송에서는 능동 유입·유출과 수동 확산을 나눠 추정할 수 없는 범위를 정확히 구했습니다. 기질 억제식은 서로 다른 양의 농도 세 곳에서 속도를 알면 식별됩니다.

In the linear transport specialization of Eqs 9 and 12–13, write x for medium and y for intracellular concentration. Two transport maps agree iff both apparent coefficients agree, by testing the axes or two linearly independent strictly positive pairs. Thus the entire admissible fiber is (i−h,e−h,p+h) for −p≤h≤min(i,e). For nonnegative coefficients it is a singleton exactly if p=min(i,e)=0. As long as these coefficients enter only through this net flux, the complete vector field and hence all concentration trajectories with the same initial conditions are unchanged. Two exact flux observations uniquely determine the two unconstrained apparent coefficients iff the concentration pairs have nonzero determinant. At singular designs the linear measurement map has a kernel.
For Eq 3 with V,K,I positive the substrate-inhibited rate has derivative of sign K−x²/I, so its maximum occurs at √(KI). Three distinct positive concentrations with their exact isolated rates determine the quadratic x/r=K/V+x/V+x²/(IV) by interpolation. For coefficients c₀,c₁,c₂ in increasing powers recover V=1/c₁, K=c₀/c₁, I=c₁/c₂. These are isolated rate measurements, not a claim that intracellular concentrations supply those rates.

**오식·해석 감사** 식 12–13의 겉보기 계수에는 확산이 포함됩니다. 식 7의 포화 수송에는 같은 비식별성을 바로 적용할 수 없습니다.

**형식증명 (Lean 4)** 순수송량 보존 변환의 필요충분조건 및 세 계수가 음수가 되지 않는 전체 구간.

**수치·기호 검증 (SymPy)** 수송 관측 행렬의 영공간과 두 점의 행렬식, 기질 억제 속도의 극값과 역수 변환.

**남은 필수 분기** 여러 실험을 합친 비선형 수송·대사 계의 식별성과 개인별 농도 예측.

## 순환 종양세포가 혈관 갈림길에서 정지하는 조건 · haemodynamic-dependent-arrest-circulating-tu-4159802102482x

**부분 해결**  [원문](https://doi.org/10.1038/s41598-021-02482-x) · PMC8636484, Eqs 1–6, Fig 1–2, simulation geometry

**등록 범위** Incompressible bifurcation flow, 30/45/90 degree geometries, inertial trajectories, gravity and adhesion-dependent arrest.

비압축 조건의 연산자 오식을 양방향 반례로 확인했습니다. 균일한 흐름에서 음이 아닌 일정한 힘과 균형을 이루는 상대 속도는 유일합니다.

The field v=(x,0,0) with pressure −ρx²/2 satisfies the printed harmonic equation and the momentum balance, yet has divergence one. Conversely in a cylindrical segment take v=(a(R²−y²−z²),0,0) for positive a and pressure −4aμx. The convective term vanishes, the axial Laplacian is −4a and the divergence is zero. This satisfies momentum and no slip on the cylindrical wall. These are tests of the differential identities only. Conserving volume on all small control volumes requires zero divergence by the divergence theorem.
Substitution of Re=ρDu/μ and projected area πD²/4 into the printed drag law for positive material parameters gives the displayed expression for speed u>0. Continuous extension gives zero at u=0 despite the singular drag coefficient. The factor multiplying u is positive and nondecreasing, so the drag is strictly increasing and unbounded. By continuity every nonnegative load has one balancing speed, zero precisely for zero load. This is a mathematical property of the correlation as written, not validation at arbitrary Reynolds numbers.

**오식·해석 감사** 식 1의 벡터 라플라시안이 0이라는 조건은 속도의 발산이 0이라는 비압축 조건과 다릅니다. 실제 계산 코드가 잘못됐다고 단정하지 않습니다.

**형식증명 (Lean 4)** 조화 조건과 비압축 조건을 구분하는 두 반례의 도함수 및 보정 항력의 엄격한 증가.

**수치·기호 검증 (SymPy)** 두 유속장의 압력·운동량 방정식 및 입자 항력식의 소거.

**남은 필수 분기** 30·45·90도 분기에서 저속 영역, 세포의 관성 궤적 및 부착에 따른 정지율.

## 종양 혈관의 두 VEGF 수용체와 가지 형성 · computational-modeling-quantify-contri-fphys201900288

**부분 해결**  [원문](https://doi.org/10.3389/fphys.2019.00288) · PMC6445957, Eq 1, Figs 4–5, Dll4 threshold and receptor transcription

**등록 범위** Joint VEGFR1/2 and lateral inhibition, quantitative tip selection, network architecture and sprouting over time.

기저 발현을 반영해 조절인자 농도가 전사 반응의 임계값을 넘는 정확한 조건을 구했습니다.

Assume a,M₀,h>0 with nonnegative modulator. In Eq 1 the value at M₀ is (1+1/a)/2. Absolute response 1/2 occurs exactly at x=1−2/a, possible iff a≥2, including zero when a=2. For a>1 and threshold t the strict test r>t always holds below 1/a, holds for x>0 at 1/a, and never holds for t≥1. In between it is x>(t−1/a)/(1−t), which converts back by taking the positive h-th root and multiplying by M₀. For a=1 response is constant one. For 0<a<1 it decreases from 1/a toward one: all finite x pass t≤1, none pass t≥1/a, otherwise x<(t−1/a)/(1−t). These cases follow by multiplying by 1+x>0. They describe a production rate, whereas the sprouting decision depends on accumulated Dll4 mRNA.

**오식·해석 감사** 식 1에서 M₀는 기저와 포화 사이의 중점입니다. a=2일 때 이 지점의 정규화 반응은 3/4로 절대 절반과 다릅니다.

**형식증명 (Lean 4)** 반최대 표기의 반례와 보정 중점, 절대 절반 조건 및 임계값 부등식.

**수치·기호 검증 (SymPy)** 기저 반응을 포함한 중간값·기울기와 역함수.

**남은 필수 분기** 두 수용체와 이웃 세포의 억제 신호를 결합한 Dll4 축적, 선단 세포 선택과 혈관망의 시간 변화.

## 내성 암세포에 대한 단일·병합 약물 최적제어 · optimal-control-cancer-chemotherapy-hybrid-260911197

**부분 해결**  [원문](https://arxiv.org/abs/2609.11197) · arXiv 2609.11197, state and cost equations, mutation matrix, Algorithms 1–2, Hamiltonian verification and numerical examples

**등록 범위** Trait mixture with and without mutations, bounded single and double control with interactions, full trajectory cost, convergence and optimality.

시점별 해밀토니안의 전체 최소점을 단일 제어의 닫힌 식과 병합 제어의 유한 후보 비교로 구했습니다.

Freeze the state and costate, collecting the coefficients of the saturating effects in the Hamiltonian as A,B,C, with positive marginal costs g,h. For U=0 there is one choice. Otherwise F(u)−F(v)=(u−v)[g−A/((1+u)(1+v))]. This gives the unique minimum at zero for A≤g, at U for A≥g(1+U)², and at √(A/g)−1 otherwise. In the interior the difference is g(u−v)²/(1+u). For g=1,A=1/2 the derivative at the minimizing zero is positive, disproving unrestricted use of an interior stationarity equation.
For two finite bounds the displayed change of variables sends the feasible box bijectively onto a compact rectangle inside [0,1)². Minimize each edge by the scalar rule with adjusted benefit A−Cy or B−Cx, including collapsed intervals and corners. If C=0 solve independently. Otherwise every interior candidate satisfies y=(A−g/(1−x)²)/C and
(B−Cx)[(C−A)(1−x)²+g]²−h C²(1−x)⁴=0.
This polynomial is nonzero at x=1 if B≠C. If B=C its quotient by 1−x tends to Cg²≠0. Keep only feasible interior roots satisfying both derivative equations. Comparing all surviving costs and the boundary minima gives every global pointwise minimizer, including ties.
Finally with replication r>0 and mutation fraction θ>0, a column totals r exactly if the off-diagonal destination weights sum to one. For the printed 21-point example the replication values 2/(1+3x) lie in [1/2,2]. A Gaussian kernel of width 5 normalized by integration over a unit interval has multiplier at least one on the unnormalized exponential. Each of the twenty other samples is at least exp(−2.25/50)>0.95, so their sum exceeds 19. Dividing each off-diagonal weight by the positive sum corrects the column under the stated no-self-mutation convention. This audit applies to literal sampling, not an implementation that already rescales the weights.

**오식·해석 감사** 제약 경계에서는 미분값이 0일 필요가 없습니다. 연속 확률밀도를 유한 격자에 그대로 대입하면 변이로 인한 총량도 보존되지 않습니다.

**형식증명 (Lean 4)** 단일 제어 비용 차이와 내부 최소점, 경계 반례, 변이 행렬의 열 합 보존 조건.

**수치·기호 검증 (SymPy)** 두 제어의 편미분과 헤세 행렬식, 내부 해를 찾는 5차 이하 다항식과 경계 반례.

**남은 필수 분기** 변이 유무에 따른 전체 시간 경로의 전역 최적성, 상태와 수반변수의 결합, 반복 알고리즘 수렴.
