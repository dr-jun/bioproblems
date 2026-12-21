# Track B 48 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 줄기세포의 지연 피드백과 지속 진동 구간 · delayed-self-regulation-leads-states-13062538

**완전 반증**  [원문](https://arxiv.org/abs/1306.2538) · eq:one-ge-circuit, Figures 1c–d and 2, text following Figure 2

**등록 범위** Fixed nonnegative somatic history, finite fixed delay, positive decay, strictly increasing bistable Hill feedback and positive finite rectangular drive. Test the stated positive-width interval of drive durations supporting sustained oscillations, not the existence of finite transients.

새 반증이다. 단일 유전자 모형에서 지연을 고정하면 비수렴을 허용하는 자극 길이는 많아야 하나다. 따라서 그림 2의 폭이 있는 영구 진동 구간은 성립하지 않는다.

**Quantifier.** Figure 2 and the paragraph immediately following it require a nonempty open interval of durations at fixed sufficiently large delay. We refute this asymptotic claim for every finite delay. No digitization or inference about an unstated numerical Hill exponent is needed.

Use the same nonnegative continuous somatic history for each duration, with β, S, α₀, α₁ positive and the paper's bistable Hill curve. Write F=H/β. Its intersections with the diagonal are 0, e, h with 0<e<h. F(x)−x has signs −,+,− on the three intervening positive intervals because x^(n−1)/(S^n+x^n) increases then decreases for n>1. The stated bistable regime has two distinct positive intersections. For zero delay the post-drive scalar autonomous equation converges by monotonicity on each interval. For τ>0, variation of constants on consecutive intervals of length τ gives existence, uniqueness and nonnegativity. The bound max(history maximum,(α₀+α₁)/β) and bounded derivative give precompact forward histories by Arzelà–Ascoli. The jump in forcing changes no integral at a single time.

For d₁<d₂ the longer drive adds a strictly positive integral from d₁ up to min(t,d₂) for t>d₁. The nonnegative feedback difference preserves strict separation for all subsequent finite times. Take both histories at a common T>d₂+τ. On the cone of nonnegative continuous histories the now autonomous semiflow is continuous and strongly order preserving. Indeed any distinct ordered initial histories differ strictly on a relative interval, so strict increase of H gives a strictly positive present difference by time τ, persisting thereafter by the exponential kernel. After 2τ the entire history is strictly ordered with a positive minimum gap, also giving the neighborhood condition by continuity.

Apply [Hirsch and Smith, Monotone Dynamical Systems, Theorem 1.16](https://escholarship.org/content/qt5wr8t3rq/qt5wr8t3rq_noSplash_63515f7d26280b4655b2f09dbf7fae7c.pdf#page=16). Either the two omega sets coincide within the equilibria, or every history in the first lies strictly below every history in the second in the partial order. The first case forces convergence by connectedness of each tail limit and finiteness of equilibria. In the second case take preimages within the invariant limit sets at a fixed time greater than 2τ. Strict separation of their images at the present coordinate implies M₁<m₂ by compactness, where m and M are minimum and maximum present values.

If an orbit does not converge, m<M since invariance fixes the entire history when present values coincide. Take complete trajectories in the limit set through its extrema, obtainable by iterated preimages. At those extrema the derivative vanishes, so m≥F(m) and M≤F(M). Consequently m≤e or m≥h, whereas M>0 forces e≤M≤h. Thus m≤e≤M. Two nonconverging durations would force e≤M₁<m₂≤e, impossible. In particular even the two distinct trisection points of any asserted positive-width band cannot both sustain oscillations. The proof leaves no assertion that an exceptional duration must exist. The biological interpretation of the simulation is separate.

**오식·해석 감사** 유한시간 진동은 가능하다. 그림 1의 특정 자극 한 점과 실제 세포의 중간 상태 유무는 이 반증의 대상 밖이다.

**형식증명 (Lean 4)** 힐 함수의 순서 보존, 극값 부등식의 중간점 포함과 엄격한 순서의 모순.

**수치·기호 검증 (SymPy)** 대표 지수 4에서 고정점 다항식과 자극 차의 양의 응답.

## 조혈줄기세포 분화와 발현 엔트로피 · haematopietic-stem-cells-entropic-landscapes-171207870

**완전 반증**  [원문](https://arxiv.org/abs/1712.07870) · Entropy Estimation, eq.entropy and both differentiation series

**등록 범위** Does restricting expression programs force the binary per-gene Shannon entropy to decrease along differentiation, including zero expression bins and equiprobable states?

논문이 두 계통에서 관찰한 비단조성을 설명하는 수학적 반례다. 가능한 발현량을 4개에서 2개로 줄여도 발현 유무의 엔트로피는 증가할 수 있다.

Use exactly the zero versus positive bins in eq.entropy. Start with four equally likely distinct expression programs at levels 0,1,2,3, condition on the nested subset {0,1}, then {1}. These strictly increasing hard constraints reduce full uniform entropy from 2 bits to 1 to 0. But the zero-bin probabilities are 1/4, 1/2, 0. Four times the first binary entropy gain in natural units is 3 ln 3 − 4 ln 2 = ln(27/16)>0, followed by a drop to zero. The natural-log proof transfers to bits by division by ln 2>0. Replicating the coordinate across genes gives the same counterexample to a mean of marginal entropies. For p strictly between the endpoints the derivative in bits is log₂((1−p)/p), and continuity with 0 log 0=0 handles both endpoints. A decrease requires movement away from the balanced split. Nested support alone does not impose that movement. This refutes the universal implication, without challenging the fitted shrinkage estimates or asserting a law about thermodynamic free energy.

**오식·해석 감사** 미시상태 전체의 균등 엔트로피와 발현 유무로 묶은 엔트로피는 다르다. 원저자의 실험적 반론과 구분한다.

**형식증명 (Lean 4)** 양 끝 엔트로피와 1/4에서 1/2로 갈 때의 엄격한 증가를 실수 로그로 증명했다.

**수치·기호 검증 (SymPy)** 이계도함수, 양 끝 극한, 엔트로피 차의 정확한 값.

## 조영제 입력 배율에 따른 MRI 약동학 추정 오차 · relative-sensitivities-dce-mri-6jjmr201605018

**부분 해결**  [원문](https://doi.org/10.1016/j.jmr.2016.05.018) · PMC4958517, Equations 1–7, Appendix 1a and 2a

**등록 범위** Positive AIF multiplier, original TP and SSP estimates including exchange and kep, boundary identifiability, scaling sensitivity in fits and subject data.

표준 모형에서는 입력을 b배로 하면 전달계수와 부피분율을 각각 1/b배로 바꿔 신호를 보존한다. 유한 교환 모형에서는 이 대칭이 깨진다.

In Eq. 4, fixing K/v leaves the kernel unchanged. Thus β=b>0 multiplies [CRo] by b. Under K→K/b, v→v/b Eq. 6 and hence Eq. 7 are invariant wherever both parameter vectors are feasible. If no tracer enters, parameters cannot be identified. At v=0 Eq. 2 is undefined, and an infeasible v/b>1 cannot be a symmetry of constrained fits.

Take equal baseline relaxation rates and vi=1−v with 0<v<1. Subtract baseline from Eq. 1 and select the smaller root of P=0. The discriminant before clearing v is (x+k/v)²−4kx, strictly positive for k,x>0. Direct substitution gives b P(bx,k,v/b,z)=(1−b)vz² at a root. For positive enhancement this vanishes only at b=1. The zero-signal case is degenerate. This computation distinguishes a forced change at fixed exchange from the empirical variation in a joint nonlinear fit.

**오식·해석 감사** 논문의 근사적인 적합 경향을 정확한 등식으로 확대할 수 없다.

**형식증명 (Lean 4)** 표준 모형의 배율 대칭과 물 교환 모형의 이차식 잔차.

**수치·기호 검증 (SymPy)** 판별식, 배율 변환, 유출 속도비의 불변성.

**남은 필수 분기** 교환 시간까지 다시 적합한 경우의 오차 민감도와 실제 환자별 최적화 결과.

## 종양의 간질압과 혈관을 통한 약물 유입 · interstitial-fluid-flow-drug-nalpone0070395

**부분 해결**  [원문](https://doi.org/10.1371/journal.pone.0070395) · PMC3734291, Eqs 12–13 and 20–23

**등록 범위** Coupled tissue, vascular, lymphatic, drug transport and sequestration model with local flux reversal, including distributed heterogeneous delivery.

혈관 투과도가 커질 때와 림프 배출이 줄 때 간질압은 같이 오를 수 있지만 유입량은 반대로 변한다.

Absorb the oncotic correction in P and use the volume-specific conductances in Eqs. 12–13. In a homogeneous steady volume without net lateral fluid flux, a,b>0 and P>L give p=(aP+bL)/(a+b), Qv=−Ql=ab(P−L)/(a+b). Raising a raises both p and Qv. Lowering b raises p but lowers Qv. From the witness, taking a=3 or b=1/3 separately gives the same p=3/2 and respective influxes 3/2 and 1/2. At fixed positive vascular concentration and zero initial tissue drug these multiply the incoming convective contribution of Eq. 23, holding the diffusive contribution fixed. At P=L there is no convection. For P<L one must use the outgoing concentration in the negative-flow term. With either conductance zero the through-flow is zero, and with both zero the balance does not determine p. The local balance does not replace the spatial PDE.

**오식·해석 감사** 압력 하나로 약물 전달을 판정할 수 없다는 논문의 해석과 일치한다.

**형식증명 (Lean 4)** 국소 유량 평형과 같은 압력 상승에서 유량이 반대로 변하는 두 반례.

**수치·기호 검증 (SymPy)** 혈관·림프 전도도별 압력 및 유량 민감도.

**남은 필수 분기** 이질적인 혈관망과 세포 내 축적까지 포함한 공간·시간 분포.

## 두 약물을 함께 쓸 때 이상반응 신호의 통계 모형 · propensity-score-adjusted-three-i101002sim8457

**부분 해결**  [원문](https://doi.org/10.1002/sim.8457) · PMC9292662, Equations 8–17, especially 15

**등록 범위** Adjusted interaction null, compound Poisson mixture, positive-count truncation, posterior and empirical detection in reporting data under the original constraints.

식 15의 첫 성분에서 관측 건수 N 대신 기대 건수 E로 정규화해야 한다.

After setting the interaction coefficient to zero, Eq. 8 multiplies single-drug odds and divides by baseline odds. With adjustment, Eq. 12 sums the corresponding individual risks. Given E>0 and a gamma rate β, mixing a Poisson(Eλ) count gives f(k)=Γ(k+α)/(Γ(α)k!) (β/(β+E))^α (E/(β+E))^k. Thus p(E)=1−f(0). At k>0 the point mass contributes zero. Divide numerator and denominator by P₂>0 and set w=P₃/P₂. The corrected denominator is independent of k. The component-2 posterior is f₂/(f₂+wf₃), as in Eq. 17. For P₂=0 use the original weights, and if E=0 or both continuous weights vanish, positive-count conditioning is undefined.

Take P₁=P₂=P₃=1/3 with the witness parameters. At k=1 the displayed and correct denominators agree. For every k≥2 the printed first term k/(1+k) exceeds 1/2. All numerators are positive, so the printed sum is strictly below one. The auxiliary single-component series also sums to (1+ln 2)/2 in place of one. This is a formula audit, with no inference about the implementation used on the data.

**오식·해석 감사** PMC 수식과 설명에 같은 N 표기가 있다. 문자 그대로 적용하면 전체 질량이 1보다 작아진다.

**형식증명 (Lean 4)** 혼합확률의 양수 조건화와 원문 분모의 반례를 증명했다.

**수치·기호 검증 (SymPy)** 기하분포 성분의 질량 결손과 사후확률 합.

**남은 필수 분기** 성향 점수 추정, 우도 적합과 실제 신고 자료에서의 신호 검출 성능.

## 암세포의 표현형 전환과 분열·사멸의 상호작용 · integrative-phenotype-structured-parti-230909569

**부분 해결**  [원문](https://arxiv.org/abs/2309.09569) · advection-selection-mutation, eq f_S, advection-selection-mutation_re and entropy-dependent equation

**등록 범위** Entire phenotype distribution under intracellular flow, selection and division-associated transitions, including differing birth rates, simulations, heterogeneity feedback and scaled variables.

모든 표현형에 같은 사멸률을 적용하면 사멸률은 조성식에서 사라진다. 분열률은 전환을 거친 새 세포 분포를 통해 남는다.

On the paper's full plane assume integrable rates, no flux at infinity and unit mass Gaussian P. Tonelli gives ∫M(z,y)dz=r(y). Thus the birth term cancels the outgoing term exactly. Integrating gives ρ′=ρ(r̄−ρd̄). For ρ>0 division by mass gives ∂ₜp+div(fp)=P∗(rp)−r̄p−ρ(d−d̄)p. The last term vanishes under the simulation's constant mortality. The zero population has no normalized distribution. A truncated numerical domain requires explicit boundary and loss terms.

For affine map T with Jacobian J=AC the pushed density is v=J u∘T and kernel K=J M∘(T,T). Changing variables in the gain gives J² M(Ty,Tz)u(Tz)=K(y,z)v(z), and loss requires v(y) by the same computation. With J=6 and local density 2, the missing factor changes a unit-kernel gain integrand from 72 to 12 even before considering the shifted argument. This concerns the displayed scaled equation, not the simulation code.

**오식·해석 감사** 정규화한 방정식에서 두 전환항 모두 원래 밀도 u 대신 변환한 밀도 u_re가 필요하다.

**형식증명 (Lean 4)** 정규화한 조성식의 상쇄, 좌표 변환에서 밀도 누락의 반례와 보정.

**수치·기호 검증 (SymPy)** 성장·사멸 및 전환 손실 상쇄와 야코비안 인자.

**남은 필수 분기** 엔트로피 되먹임과 서로 다른 성장률을 포함한 분포의 시간 경과 및 논문의 비교 실험.
