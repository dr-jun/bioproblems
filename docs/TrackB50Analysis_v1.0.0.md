# Track B 50 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 줄기세포 군집 밀도와 세포 운명 경계 · etv4-is-mechanical-transducer-4155602401415w

**완전 증명**  [원문](https://doi.org/10.1038/s41556-024-01415-w) · PMC11178500, Fig. 7 and Methods Eqs 1–8

**등록 범위** Radial reaction diffusion with finite central density and absorbing unit boundary, uniform initial disk, cooperative integrin switch and downstream ETV4 to lineage relation.

원문의 원판 모형에서 세포 밀도는 중심에서 가장 높다. 중심 밀도가 반응 문턱을 넘을 때만 내부 경계가 하나 생기며, 협동성이 클수록 경계가 날카로워진다.

**Scope of the model.** The explicit mathematical question preceding Fig. 7 is how a smooth density gradient can generate a sharp boundary. The modeled quantity is integrin activity. Eq. 8 gives the direction of the downstream signal, without a kinetic equation for ETV4. No quantitative fate probabilities are posited.

On the unit disk take D>0, finite α, 0<r₀≤1 and C₀>0. Removing the factor exp(αt) gives the Dirichlet heat equation. Radial separation gives the regular eigenfunctions J₀(λⱼr) with positive zeros λⱼ of J₀. Their squared norms in measure r dr are J₁(λⱼ)²/2 by the Bessel equation. Integrating the initial disk against a mode yields C₀r₀J₁(λⱼr₀)/λⱼ by the flux identity. The Fourier-Bessel expansion therefore gives precisely Eq. 4 in scaled units. Completeness gives the initial value in weighted L² and at continuity points. The jump at r₀ has the usual half-sum trace, so one cannot require pointwise equality at the jump. For positive time exponential damping gives smooth convergence and the heat energy identity gives uniqueness.

Removal of uniform growth preserves radial order. In a cap x₁>s>0 compare heat values with their reflection about x₁=s. Reflected points lie closer to the center and initial data are nonincreasing radially. The reflected-minus-original difference has nonnegative boundary data, zero on the reflecting plane and strictly positive on the curved boundary at positive time by interior positivity. Comparison and the strong maximum principle give strict positivity inside. The boundary point lemma on the reflecting plane gives Cᵣ<0 at each interior radius r>0. This applies for initially discontinuous data by positive-time regularity and comparison in the weak initial trace. At r=0 symmetry gives derivative zero.

For Kd,L₀,n>0 substitution of Eq. 6 into Eq. 5 gives Eq. 7 with the displayed β. Extend continuously by θ=1 at C=0. The unique half-activity density is 1/β. If C(0,t)>1/β there is exactly one interior radius with that value, otherwise none, with center equality giving only a single central point. For a smaller experimentally defined colony edge replace zero density by the measured edge density and require strict straddling, allowing equality at an endpoint. The spatial slope there is −nβCᵣ/4. More generally the ratio of densities for activities 0.1 and 0.9 is 81^(1/n), which tends to one. Thus the model accounts for sharp signal localization without a discontinuous density. With zero initial mass the field stays zero and there is no threshold. The experimental transduction and lineage interpretation is conditional on Eq. 8, not a further PDE inference.

**오식·해석 감사** 식 8의 인테그린에서 ETV4로 이어지는 경로는 논문이 둔 생물학적 연결이다. 계산으로 세포 운명 자체의 인과성을 확인한 범위는 아니다.

**형식증명 (Lean 4)** 반응의 순서, 반치 경계의 필요충분조건과 양 끝의 값.

**수치·기호 검증 (SymPy)** 베셀 함수 모드별 편미분 방정식, 계수 원시함수, 힐 반응 기울기.

## 암 발생률로 구별할 수 있는 단계별 변화율 · parameter-estimation-multistage-clonal-expan-nalpcbi1005431

**부분 해결**  [원문](https://doi.org/10.1371/journal.pcbi.1005431) · PMC5367820, Eqs 1–4 and 8–14, Figs 2–3

**등록 범위** Two-, three- and four-stage positive rate models with perfect age-specific hazards, finite-age product approximation, practical identifiability and actual profile likelihoods.

이상적인 발생률 곡선은 2·3·4단계에서 각각 3·4·5개 조합을 구별한다. 유한 연령 구간에서는 단계별 속도의 곱을 보존하는 근사가 균일해진다.

Let a=−pq>0, g=−(p+q), p<0<q. The common D satisfies D″=gD′+aD with D(0)=1, D′(0)=0. Thus L is positive and increasing for positive times and grows linearly at infinity. Exact hazards on any open age interval specify the full analytic curve by continuation. Write y=L′. Then y′=a+gy−y². In Eq. 2 h=R y, R=νX/α. The ratios h″(0)/h′(0) and h‴(0)/h′(0) recover g and g²−2a, respectively. Then R=h′(0)/a.

In Eq. 3 saturation recovers N=νX. For b=μ₁/α the next three derivatives starting at order two are Nba times (1,g,g²−2a−3ba). Thus ba, g, a, b follow, and the ordered quadratic roots recover p,q. In Eq. 4 saturation again gives N. Differentiating −log(1−h₄/N) recovers the three-stage expression with amplitude μ₁ and b=μ₂/α, so the same argument recovers all five combinations. These are exhaustive as the displayed functions factor through them. Zero input or a zero forward rate destroys reconstruction and is excluded from the positive-rate assertion.

For x≥0 the difference x−(1−exp(−x)) lies between 0 and x²/2 by integration. Thus at fixed R=Nb, h₃ differs from RL by at most RbL²/2. For four stages set R=Nμ₁b, H=∫₀ᵗL and J=∫₀ᵗL². The difference RH−h₄ lies between 0 and R(bJ+μ₁bH²)/2, by applying the inequality first inside and then outside the integral. This is uniform on bounded ages along b,μ₁b→0, explaining a likelihood ridge without equating practical and structural identifiability.

**Independent numerical check.** The accompanying reproducible script uses the linked article's [case counts](https://pmc-oa-opendata.s3.amazonaws.com/PMC5367820.1/pcbi.1005431.s001.csv) and [population](https://pmc-oa-opendata.s3.amazonaws.com/PMC5367820.1/pcbi.1005431.s002.csv). Summing 1973–2012 by age gives 45,331 cases over 476,723,580 population-years. With age midpoints and the product limits the optimized Poisson negative log likelihoods relative to the saturated fit were approximately 181.57, 122.40 and 102.63. The three-stage product estimate gives r₃≈0.02325 and the four-stage product gives r₄≈0.02718. In the four-stage fit changing both b and μ₁b from the limit to 10⁻⁵ and profiling only the scale adds about 0.020 to the objective. These are finite-design calculations, not certified global maxima.

**오식·해석 감사** 식 8의 제곱근과 식 10의 세제곱근을 유지했다. 독립 수치 계산은 논문과 연령 처리와 재매개화 방식이 다르다.

**형식증명 (Lean 4)** 포화값과 2∼4차 도함수로 3단계 모형 계수를 유일하게 복원하는 대수.

**수치·기호 검증 (SymPy)** 로그 미분과 초기 도함수. 별도로 공개 집계표로 수치 적합을 계산했다.

**남은 필수 분기** 원문과 같은 우도에서 전체 프로파일과 99% 구간, 전역 최적값의 재검증.

## 배아 유사체 크기에 따른 대칭 깨짐과 성장 정지 · self-organization-drives-symmetry-breaking-250718887

**부분 해결**  [원문](https://arxiv.org/abs/2507.18887) · eq:activator, eq:repressor, eq:boundary_a/b, Figs 1 and 3

**등록 범위** Dependence on radius and boundary parameters, fixed and fluctuating initialization, power and exponential regimes of relative growth and area.

상대 성장률이 거듭제곱으로 감소할 때 면적 자체가 정확히 거듭제곱이 되는 경우는 지수 1이다. 지수 꼬리에서는 면적이 양의 한계에 도달한다.

For S(t₀)>0 and t₀>0, integrate the measured relative growth. On an exact early segment, log(S(t)/S(t₀))=A(t^(1−γ)−t₀^(1−γ))/(1−γ) except at γ=1, when S/S₀=(t/t₀)^A. In an exponential tail starting at T the limiting area is S(T) exp(B exp(−βT)/β) for β>0. If the rates are smoothly matched one must have β=γ/T and B=A exp(βT) T^(−γ). Matching only values imposes just the latter. The dimensionless 0.25 with degradation 0.14 per hour converts to 0.035 per hour. These consequences of exact segment laws cannot diagnose a phase transition from an approximate fit.

For positive equal activator and repressor concentrations P=1/2 for all h, and at zero-zero a convention is required. Rotationally invariant initial data and circular homogeneous Robin conditions preserve radial symmetry on any interval of uniqueness, since rotation yields a solution of the same problem. Thus the small random fluctuations specified by the authors matter when interpreting their simulation. This is not a refutation of a trend under random starts.

**오식·해석 감사** 힐 함수는 양의 입력이 같을 때 언제나 1/2이다. 본문의 0은 별도로 채택하는 스위치 규칙에서만 가능하다.

**형식증명 (Lean 4)** 양의 동률에서의 반례와 보정값, 성장률 감소 및 시간 척도 환산.

**수치·기호 검증 (SymPy)** 상대 성장률의 두 구간 적분식과 힐 함수 동률.

**남은 필수 분기** 군집 반경과 반응 경계 계수에 따른 비대칭 모드 선택, 실험별 전환 시점.

## 장시간 조사에서 DNA 양과 세포 생존율 · modeling-survival-change-amount-01093jrrrrw110

**부분 해결**  [원문](https://doi.org/10.1093/jrr/rrw110) · PMC5465389, Eqs 1a–9b and experimental protracted fractions

**등록 범위** Nonnegative pulses, full and linearized lesion equations, finite repair window, cross terms and DNA accumulation as a mechanism for observed low-dose hypersensitivity.

원문의 근사를 쓰지 않아도 구간별 손상을 정확히 전파할 수 있다. 선형화한 식의 두 조사 사이 교차항은 복구 시간이 지나면 사라진다.

For nonnegative source pulses reset x to x plus the pulse at each arrival. Separation or direct differentiation gives the displayed Riccati solution for k>0. For b=0 the linear solution is exact and for k=0 the limit is x₀/(1+2bx₀t). If b,x₀,t>0 the nonlinear value is strictly smaller than the linear estimate. For b,k>0 the area under x on an interval is log(1+2bx₀(1−exp(−kt))/k)/(2b). Integrating Eq. 3 by Eq. 1a yields (x₀−x(t))/2+(a−k/2)∫x for accumulated lesions, separately before each reset.

Under Eq. 1b each pulse weight is k_d gₙ zₙ. With repair window T and lag d≥0 the overlap integral is (exp(−kd)−exp(−k(2T−d)))/(2k) for d<T, zero for d≥T. In particular d=0 gives the squared weight with its own gₙ. Taking g₁=1,g₂=2 and equal unit z gives sum 5 rather than 2 from repeating index 1. The long-window approximation requires control of omitted tails. Larger gₙ increases the positive-weight damage terms, but mechanistic attribution to a specific phase requires the experimental distributions.

**오식·해석 감사** 식 6의 자기항에 쓰인 gᵤ는 합의 첨자에 맞추면 gₙ이다. 유한 복구식은 두 펄스가 겹칠 때만 유효하다.

**형식증명 (Lean 4)** 연속 구간 전파의 합성법칙과 선형식이 손상량을 과대평가하는 조건.

**수치·기호 검증 (SymPy)** 비선형 원식의 해와 유한 복구 기간 동안 두 펄스의 겹침 적분.

**남은 필수 분기** 세포주기별 DNA 분포와 생존 자료를 결합한 과민성의 정량적 설명.

## 흑색종의 증식·침윤 상태와 면역 신호 · dynamical-modeling-proliferative-invas-jitc2023006766

**부분 해결**  [원문](https://doi.org/10.1136/jitc-2023-006766) · PMC10496669, E1–E4 and the core and extended networks

**등록 범위** Shifted Hill network, feed-forward versus feedback, IFNγ signaling and phenotype-dependent PD-L1 expression including multiple stable states and the sample comparison.

다른 전사 조절을 고정하면 두 신호의 효과는 로그 척도에서 분리된다. 원래 발현량 척도에서는 두 신호의 방향에 따라 상호작용의 부호가 갈린다.

At a node with fixed regulators, multiply all constant activation divisors and the other input factors into G>0. At decay k>0 the exact solution is A*=G H(x,λ)H(y,μ)/k plus the initial displacement times exp(−kt). The mixed four-corner difference from (0,0) is G/k times Δ, with either absent input or unit fold giving zero. Both inhibitory or both activating factors give positive interaction, and oppositely directed factors give negative interaction. All positive folds permit logs, for which the mixed difference is identically zero. If one literally repeats the first inhibitor for two different indices, taking normalized x₁=0, x₂=1 and λ=1/2 yields 1 instead of 3/4. The intended product runs once over each indexed inhibitor. The calculation provides a conditional network diagnostic, not independence of the inputs in feedback equilibrium.

**오식·해석 감사** 식 1의 억제 인자는 Nⱼ에 맞춰 j로 곱한다. 두 신호의 분리는 고정된 입력에서만 보장된다.

**형식증명 (Lean 4)** 두 인자의 가산적 상호작용 크기와 곱셈 교차비의 항등식.

**수치·기호 검증 (SymPy)** 혼합 편미분, 로그 척도의 분리와 활성화 인자 정규화.

**남은 필수 분기** 되먹임까지 푼 다중 안정 상태와 환자별 증식·침윤 상태의 발현 차이.

## 크론병 항체 치료에서 표적과 염증 지표의 시간차 · ustekinumab-dosing-individualization-crohn-d-eutics13101587

**부분 해결**  [원문](https://doi.org/10.3390/pharmaceutics13101587) · PMC8538292, PK-PD model, parameter table footnote a and simulation endpoints

**등록 범위** Two-compartment target-mediated disposition, indirect FC response, variable exposure, biochemical remission below 100 at weeks 8,16,24,32 and regimen comparison.

표적 농도 이력이 주어지면 대변 칼프로텍틴은 지수 가중 평균을 따른다. 기준값 100에 도달한 순간은 논문의 관해 조건에 포함되지 않는다.

With a given nonnegative unbound target L(t) and positive model constants set k=Kout. From footnote a the observed marker is F(0)exp(−kt)+∫₀ᵗ k exp(−k(t−s))Y(L(s))ds. The weights total one. Because H is increasing, pointwise ordered input histories and ordered initial values give ordered outputs. Baseline L=Ksyn/Kdeg returns Y=FC₀. At constant input, write f=F(0), y=Y(L), q=exp(−kt). For y<f the criterion q<(100−y)/(f−y) is exact. From f≥100 and y<100 the crossing occurs strictly after log((f−y)/(100−y))/k. At y=100 a start above 100 approaches but never crosses. If y>f the inequality reverses, and at equality of f and y the output is constant. The definition can be applied at each stated week without implying any particular target trajectory.

**오식·해석 감사** 모형의 생화학 지표를 임상적 관해나 개인별 투여 권고로 확대하지 않았다.

**형식증명 (Lean 4)** 정확한 관해 문턱과 경계, 연속 구간 합성 및 입력 순서 보존.

**수치·기호 검증 (SymPy)** 고정 표적에서의 해, 기저선 복구와 단조성.

**남은 필수 분기** 두 구획에서의 비선형 결합, 모니터링 전략과 네 평가 시점의 집단 관해율.

## 암 발생률 자료 계산 재현

S1 Data와 S2 Data를 각각 s1.csv와 s2.csv라는 이름으로 내려받아 실행한다. 첫 행 묶음은 연령 중앙값, 둘째 묶음은 연령 상단값이다. 추정치는 발병 단계별 곱의 극한 모형에 해당한다.

```python
import numpy as np, scipy.optimize as so, hashlib
def read(k):
 f=f's{k}.csv'
 print(k,hashlib.sha256(open(f,'rb').read()).hexdigest())
 return np.loadtxt(f,delimiter=',',skiprows=3)[:,1:].sum(axis=1)
C,P=map(read,[1,2])
print(C.sum(),P.sum())
nodes,w=np.polynomial.legendre.leggauss(32)
def fit(stage,off):
 t=np.arange(85)+off
 grid=t[:,None]*(nodes+1)/2
 def g(lam,h=0,m=0):
  a,q=np.exp(lam)
  def L(t):
   u=(a+q)*t
   return np.log1p(q*np.expm1(u)/(a+q))-q*t
  if stage==2:return a*q*(-np.expm1(-(a+q)*t))/(q+a*np.exp(-(a+q)*t))
  def chi(y):return -np.expm1(-y*h)/h if h else y
  if stage==3:return chi(L(t))
  z=t/2*(chi(L(grid))@w)
  return -np.expm1(-z*m)/m if m else z
 def f(lam,h=0,m=0,show=False):
  mat=P*g(lam,h,m); r=C.sum()/mat.sum();pred=r*mat
  nll=np.sum(pred-C+C*np.log(np.maximum(C,1)/pred))
  if show:print(stage,off,np.exp(lam),r**(1/3) if stage==4 else r,nll,[(s,f(lam,s,s if stage==4 else 0)-nll) for s in [1e-7,1e-5,.001]] if stage>2 else [])
  return nll
 r=so.minimize(f,np.log([.14,.00001]),method='Nelder-Mead',bounds=[(-3,-1),(-17,-6)],options={'xatol':1e-10})
 f(r.x,show=True)
for v in [.5,1.]:
 for n in range(2,5):fit(n,v)
```
