import Mathlib

/-!
# Population Spiking and Bursting in Next Generation Neural Masses with Spike-Frequency Adaptation

Formal specification for Alberto Ferrara, David Angulo-Garcia, Alessandro Torcini, and
Simona Olmi (2023), *Physical Review E* 107(2):024311 (DOI:10.1103/PhysRevE.107.024311),
`arXiv:2210.04673`.

Anchors every formal statement to exact equations and line ranges in `paper.tex`:
1. Single-population 4D QIF neural mass with SFA (`Eq. (eq:mean_field2)`, `L275-L285`),
   exact equilibrium parametrization (`Eqs. (eq:equilibriumR)-(eq:equilibriumV)`, `L347-L351`),
   slow-fast fold derivative, and sharp fourth-power cusp bistability threshold
   `(J - alpha)^4 >= 1024/27 * pi^4 * Delta^2` with exact cusp excitability `eta_c = -sqrt(3)*Delta`
   (`Sec. III.A`, `L490-L530`).
2. Single-population Jacobian `H` (`Eq. (eq:jacobian_one_pop)`, `L357-L364`), exact characteristic
   polynomial `p(lambda)` (`Eq. (eq:charact_polynomial)`, `L1068-L1070`), imaginary-axis split
   `Re[p(i*omega)], Im[p(i*omega)]` (`L1074-L1104`), Hurwitz `H3` equivalence, and verbatim audit
   of BOTH Appendix A published errata (`P_2` at `L1101` replacing `-2*v_0^2` by `-2*r_0^2`, and
   `P_3` at `L1102-L1103` replacing `2*v_0 - 2*v_0^2*(tau_a+tau_s)` by `2*r_0 - 2*r_0^2*(tau_a+tau_s)`),
   including an exact excitatory Hopf witness where `P_3_exact = 1/8 > 0` (`omega* = 1/2`) while
   `P_3_printed < 0` (wrong sign, non-real frequency) and `P_2_exact = -208 != P_2_printed`.
3. Zero-adaptation (`alpha = 0`) cubic decoupling (`Eq. (eq:mean_field)`, `L262-L267`), exact
   Routh-Hurwitz factorization proving impossibility of Hopf bifurcations for excitatory/uncoupled
   populations (`J >= 0`, `Sec. III.A`, `L490, L538`), exact inhibitory Hopf locus with sharp
   threshold `J < -4*pi*Delta*tau_s`, and exact Transverse Hopf bound `J_c > J_s + 4*pi*Delta*tau_s`
   for two excitatory populations (`Sec. III.B.2`, Fig. 6b `J_c ~ 20 + 4*pi ~ 32.566`, `L670, L682`).
4. SFA Bogdanov-Takens (double-zero) identities proving the strict window `alpha < J < (tau_a/tau_s)*alpha`
   (necessitating BOTH `alpha > 0` and `tau_a > tau_s`), exact closed-form parametrization of the
   4D Hopf manifold for `(J*r_0, alpha*r_0)` when `tau_a != tau_s`, and exact 3D reduction when
   `tau_a = tau_s` (`Sec. III.A`, `Sec. III.C`, Fig. 2, Fig. 4, Fig. 8).
5. Two symmetrically coupled 8D neural masses (`Eq. (eq:two_pop_adapt)`, `L301-L307`), exact
   longitudinal/transverse coordinate change (`Eq. (eq:transv_variables)`, `L318-L327`), exact
   symmetric-manifold invariance and `8 x 8` block-diagonalization into `H_l` (`J_s + J_c`) and
   `H_t` (`J_s - J_c`), inhibitory TLP symmetry-breaking criterion `|J_c| > |J_s|` (`L619, L964`),
   and verbatim audit of BOTH Section II published errata: `Eq. (eq:long_sym_sys)` (`L336-L338`:
   hardcoded `1` instead of `eta_bar`, plus reversed signs on `s_l'` and `A_l'`) and
   `Eq. (eq:mat_longitudinal)` (`L400-L407`: entry `(2,4) = -1/tau_a` instead of `-1`, plus
   transverse zero-block collapse if `(r_t, v_t) = (0, 0)` is substituted).
-/

namespace BioProblems.NextGenNeuralMassAdaptation

/-- Single-population 4D QIF neural mass with SFA (`Eq. (eq:mean_field2)`, `L275-L285`). -/
noncomputable def singlePopRHS (Delta etaBar J alpha tauS tauA r v s A : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => Delta / Real.pi + 2 * r * v
  | ⟨1, _⟩ => v ^ 2 + etaBar - (Real.pi * r) ^ 2 + J * s - A
  | ⟨2, _⟩ => (-s + r) / tauS
  | ⟨3, _⟩ => (-A + alpha * r) / tauA

/-- Equilibrium mean membrane potential `v_0 = -Delta / (2 * pi * r_0)` (`Eq. (eq:equilibriumR)`, `L349`). -/
noncomputable def eqV (Delta r0 : ℝ) : ℝ :=
  -Delta / (2 * Real.pi * r0)

/-- Equilibrium excitability curve `eta_bar(r_0)` parametrized by firing rate `r_0`
    (`Eq. (eq:equilibriumV)`, `L350`), with effective coupling `Jeff = J - alpha` (full 4D)
    or `Jeff = J` for the fast 3D subsystem (`bar_eta - A`, `L510-L518`). -/
noncomputable def eqEtaBar (Delta Jeff r0 : ℝ) : ℝ :=
  (Real.pi * r0) ^ 2 - Jeff * r0 - Delta ^ 2 / (4 * Real.pi ^ 2 * r0 ^ 2)

/-- First derivative `d(eta_bar)/d(r_0)` governing saddle-node folds (`L349-L350, L508-L526`). -/
noncomputable def eqEtaBarDeriv (Delta Jeff r0 : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * r0 + Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 3) - Jeff

/-- Second derivative `d^2(eta_bar)/d(r_0)^2` governing cusp criticality. -/
noncomputable def eqEtaBarSecondDeriv (Delta r0 : ℝ) : ℝ :=
  2 * Real.pi ^ 2 - 3 * Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 4)

/-- Exact cusp firing rate `r_c = (sqrt(3) * Delta / (2 * pi^2))^(1/2)` satisfying `r_c^4 = 3*Delta^2/(4*pi^4)`. -/
noncomputable def cuspRate (Delta : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt 3 * Delta / (2 * Real.pi ^ 2))

/-- Exact Jacobian `H` of the single-population 4D neural mass (`Eq. (eq:jacobian_one_pop)`, `L357-L364`). -/
noncomputable def singlePopJacobian (r0 v0 J alpha tauS tauA : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2 * v0, 2 * r0, 0, 0;
     -2 * Real.pi ^ 2 * r0, 2 * v0, J, -1;
     1 / tauS, 0, -1 / tauS, 0;
     alpha / tauA, 0, 0, -1 / tauA]

/-- Exact characteristic polynomial `p(lambda)` over `ℝ` (`Eq. (eq:charact_polynomial)`, `L1068-L1070`). -/
noncomputable def charPolyReal (r0 v0 J alpha tauS tauA lam : ℝ) : ℝ :=
  (2 * alpha * r0 * (1 + lam * tauS) +
    (1 + lam * tauA) * (-2 * J * r0 +
      (4 * Real.pi ^ 2 * r0 ^ 2 + (lam - 2 * v0) ^ 2) * (1 + lam * tauS))) /
    (tauA * tauS)

/-- Exact characteristic polynomial `p(lambda)` over `ℂ` (`Eq. (eq:charact_polynomial)`, `L1068-L1070`). -/
noncomputable def charPolyComplex (r0 v0 J alpha tauS tauA : ℝ) (lam : ℂ) : ℂ :=
  let Ls : ℂ := 1 + lam * (tauS : ℂ)
  let La : ℂ := 1 + lam * (tauA : ℂ)
  (2 * (alpha : ℂ) * (r0 : ℂ) * Ls +
    La * (-2 * (J : ℂ) * (r0 : ℂ) +
      (4 * (Real.pi : ℂ) ^ 2 * (r0 : ℂ) ^ 2 + (lam - 2 * (v0 : ℂ)) ^ 2) * Ls)) /
    ((tauA : ℂ) * (tauS : ℂ))

/-- Scaled linear coefficient `tau_a * tau_s * p'(0)` of `p(lambda)`. -/
noncomputable def charPolyDeriv0Scaled (r0 v0 J alpha tauS tauA : ℝ) : ℝ :=
  2 * (-J * r0 * tauA + alpha * r0 * tauS +
    2 * Real.pi ^ 2 * r0 ^ 2 * (tauA + tauS) + 2 * v0 ^ 2 * (tauA + tauS) - 2 * v0)

/-- Scaled constant coefficient `tau_a * tau_s * p(0)` of `p(lambda)`. -/
noncomputable def charPoly0Scaled (r0 v0 J alpha : ℝ) : ℝ :=
  2 * (-J * r0 + alpha * r0 + 2 * Real.pi ^ 2 * r0 ^ 2 + 2 * v0 ^ 2)

/-- Appendix A polynomial `P_1` (`L1100`, exact). -/
noncomputable def appendixP1 (r0 v0 tauS tauA : ℝ) : ℝ :=
  1 + 4 * Real.pi ^ 2 * r0 ^ 2 * tauA * tauS + 4 * v0 ^ 2 * tauA * tauS - 4 * v0 * (tauA + tauS)

/-- Corrected Appendix A polynomial `P_2` (with `-2 * v_0^2` instead of printed `-2 * r_0^2`). -/
noncomputable def appendixP2Exact (r0 v0 J alpha tauS tauA : ℝ) : ℝ :=
  8 * (J * r0 - 2 * v0 ^ 2 - r0 * (2 * Real.pi ^ 2 * r0 + alpha)) * tauA * tauS

/-- Verbatim printed Appendix A polynomial `P_2` (`L1101`, erroneous `-2 * r_0^2`). -/
noncomputable def appendixP2PrintedL1101 (r0 J alpha tauS tauA : ℝ) : ℝ :=
  8 * (J * r0 - 2 * r0 ^ 2 - r0 * (2 * Real.pi ^ 2 * r0 + alpha)) * tauA * tauS

/-- Appendix A denominator of `P_3` (`L1103`, exact). -/
def appendixP3Denom (v0 tauS tauA : ℝ) : ℝ :=
  -tauS + tauA * (-1 + 4 * v0 * tauS)

/-- Corrected Appendix A rational expression `P_3` (with `2*v_0 - 2*v_0^2*(tau_a+tau_s)`). -/
noncomputable def appendixP3Exact (r0 v0 J alpha tauS tauA : ℝ) : ℝ :=
  (2 * v0 - 2 * v0 ^ 2 * (tauA + tauS) -
    r0 * (-J * tauA + alpha * tauS + 2 * Real.pi ^ 2 * r0 * (tauA + tauS))) /
    appendixP3Denom v0 tauS tauA

/-- Verbatim printed Appendix A rational expression `P_3` (`L1102-L1103`, erroneous `2*r_0 - 2*r_0^2*(tau_a+tau_s)`). -/
noncomputable def appendixP3PrintedL1102 (r0 v0 J alpha tauS tauA : ℝ) : ℝ :=
  (2 * r0 - 2 * r0 ^ 2 * (tauA + tauS) -
    r0 * (-J * tauA + alpha * tauS + 2 * Real.pi ^ 2 * r0 * (tauA + tauS))) /
    appendixP3Denom v0 tauS tauA

/-- 4D Routh-Hurwitz determinant `H_3 = d_3 d_2 d_1 - d_4 d_1^2 - d_3^2 d_0` of `tau_a * tau_s * p(lambda)`. -/
noncomputable def hurwitzH3 (r0 v0 J alpha tauS tauA : ℝ) : ℝ :=
  let d4 := tauA * tauS
  let d3 := -appendixP3Denom v0 tauS tauA
  let d2 := appendixP1 r0 v0 tauS tauA
  let d1 := charPolyDeriv0Scaled r0 v0 J alpha tauS tauA
  let d0 := charPoly0Scaled r0 v0 J alpha
  d3 * d2 * d1 - d4 * d1 ^ 2 - d3 ^ 2 * d0

/-- Cubic factor `q_3(lambda)` of `tau_a * tau_s * p(lambda)` when `alpha = 0` (`Eq. (eq:mean_field)`). -/
noncomputable def noAdaptCubicComplex (r0 v0 J tauS : ℝ) (lam : ℂ) : ℂ :=
  (tauS : ℂ) * lam ^ 3 +
    ((1 - 4 * v0 * tauS : ℝ) : ℂ) * lam ^ 2 +
    ((4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 : ℝ) : ℂ) * lam +
    ((4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 : ℝ) : ℂ)

/-- Two symmetrically coupled 4D neural masses with SFA (`Eq. (eq:two_pop_adapt)`, `L301-L307`),
    ordered as `Sum.inl` = population 1 `(r_1, v_1, s_1, A_1)` and `Sum.inr` = population 2. -/
noncomputable def twoPopRHS (Delta etaBar Js Jc alpha tauS tauA : ℝ)
    (x : Fin 4 ⊕ Fin 4 → ℝ) : Fin 4 ⊕ Fin 4 → ℝ
  | Sum.inl ⟨0, _⟩ => Delta / Real.pi + 2 * x (Sum.inl 0) * x (Sum.inl 1)
  | Sum.inl ⟨1, _⟩ =>
      x (Sum.inl 1) ^ 2 + etaBar - (Real.pi * x (Sum.inl 0)) ^ 2 +
        Js * x (Sum.inl 2) + Jc * x (Sum.inr 2) - x (Sum.inl 3)
  | Sum.inl ⟨2, _⟩ => (-x (Sum.inl 2) + x (Sum.inl 0)) / tauS
  | Sum.inl ⟨3, _⟩ => (-x (Sum.inl 3) + alpha * x (Sum.inl 0)) / tauA
  | Sum.inr ⟨0, _⟩ => Delta / Real.pi + 2 * x (Sum.inr 0) * x (Sum.inr 1)
  | Sum.inr ⟨1, _⟩ =>
      x (Sum.inr 1) ^ 2 + etaBar - (Real.pi * x (Sum.inr 0)) ^ 2 +
        Js * x (Sum.inr 2) + Jc * x (Sum.inl 2) - x (Sum.inr 3)
  | Sum.inr ⟨2, _⟩ => (-x (Sum.inr 2) + x (Sum.inr 0)) / tauS
  | Sum.inr ⟨3, _⟩ => (-x (Sum.inr 3) + alpha * x (Sum.inr 0)) / tauA

/-- Population permutation map `(x_1, x_2) ↦ (x_2, x_1)` (`L310-L312`). -/
def popSwap (x : Fin 4 ⊕ Fin 4 → ℝ) : Fin 4 ⊕ Fin 4 → ℝ
  | Sum.inl i => x (Sum.inr i)
  | Sum.inr i => x (Sum.inl i)

/-- Verbatim printed longitudinal ODE right-hand side (`Eq. (eq:long_sym_sys)`, `L335-L338`),
    containing 3 published errata: hardcoded `1` for `eta_bar` and flipped signs on `s_l'` and `A_l'`. -/
noncomputable def longitudinalRHSPrintedL335 (Delta Js Jc alpha tauS tauA rl vl sl Al : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => Delta / Real.pi + 2 * rl * vl
  | ⟨1, _⟩ => vl ^ 2 + 1 - (Real.pi * rl) ^ 2 + (Js + Jc) * sl - Al
  | ⟨2, _⟩ => (sl - rl) / tauS
  | ⟨3, _⟩ => (Al - alpha * rl) / tauA

/-- Cross-coupling block `B` of the 8x8 Jacobian at a symmetric fixed point. -/
def crossCouplingBlock (Jc : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, Jc, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Exact 8x8 Jacobian `J_F` of `Eq. (eq:two_pop_adapt)` at any symmetric fixed point `(r_l, v_l)`. -/
noncomputable def twoPopSymJacobian (rl vl Js Jc alpha tauS tauA : ℝ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks
    (singlePopJacobian rl vl Js alpha tauS tauA)
    (crossCouplingBlock Jc)
    (crossCouplingBlock Jc)
    (singlePopJacobian rl vl Js alpha tauS tauA)

/-- Longitudinal/transverse change-of-coordinates matrix `T` (`Eq. (eq:transv_variables)`, `L318-L327`):
    `y_l = (x_2 + x_1)/2`, `y_t = (x_2 - x_1)/2`. -/
noncomputable def ltTransform : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (-(1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))

/-- Inverse coordinate matrix `T^{-1}`: `x_1 = y_l - y_t`, `x_2 = y_l + y_t`. -/
def ltTransformInv : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin 4) (Fin 4) ℝ)
    (-(1 : Matrix (Fin 4) (Fin 4) ℝ))
    (1 : Matrix (Fin 4) (Fin 4) ℝ)
    (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- Verbatim printed longitudinal/transverse Jacobian block `H_{l,t}` (`Eq. (eq:mat_longitudinal)`, `L400-L407`),
    with erroneous entry `(2,4) = -1/tau_a` instead of `-1`. -/
noncomputable def twoPopBlockJacobianPrintedL401 (r v Jeff alpha tauS tauA : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![2 * v, 2 * r, 0, 0;
     -2 * Real.pi ^ 2 * r, 2 * v, Jeff, -1 / tauA;
     1 / tauS, 0, -1 / tauS, 0;
     alpha / tauA, 0, 0, -1 / tauA]

/-- Statement 1: Single-population equilibrium characterization (`L275-L285, L347-L351`),
    exact derivative of `eta_bar(r_0)`, sharp fourth-power cusp bistability threshold
    `(J - alpha)^4 >= 1024/27 * pi^4 * Delta^2` (`Sec. III.A`, Fig. 3), exact cusp coordinates
    (`eta_c = -sqrt(3)*Delta < 0`), and strict uniqueness of equilibria for `J <= alpha`. -/
def StatementSinglePopEquilibriumAndCusp : Prop :=
  (∀ Delta etaBar J alpha tauS tauA r0 v0 s0 A0 : ℝ,
    0 < r0 → 0 < tauS → 0 < tauA →
    (singlePopRHS Delta etaBar J alpha tauS tauA r0 v0 s0 A0 = 0 ↔
      s0 = r0 ∧ A0 = alpha * r0 ∧ v0 = eqV Delta r0 ∧ etaBar = eqEtaBar Delta (J - alpha) r0)) ∧
  (∀ Delta r0 : ℝ, 0 < Delta → 0 < r0 → eqV Delta r0 < 0) ∧
  (∀ Delta Jeff r0 : ℝ, 0 < r0 →
    HasDerivAt (eqEtaBar Delta Jeff) (eqEtaBarDeriv Delta Jeff r0) r0) ∧
  (∀ Delta r0 : ℝ, 0 < Delta → 0 < r0 →
    (2 * Real.pi ^ 2 * r0 + Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 3)) ^ 4 ≥
      1024 * Real.pi ^ 4 * Delta ^ 2 / 27) ∧
  (∀ Delta : ℝ, 0 < Delta →
    let rc := cuspRate Delta
    let Jeffc := 2 * Real.pi ^ 2 * rc + Delta ^ 2 / (2 * Real.pi ^ 2 * rc ^ 3)
    0 < rc ∧
    eqEtaBarDeriv Delta Jeffc rc = 0 ∧
    eqEtaBarSecondDeriv Delta rc = 0 ∧
    Jeffc ^ 4 = 1024 * Real.pi ^ 4 * Delta ^ 2 / 27 ∧
    eqEtaBar Delta Jeffc rc = -Real.sqrt 3 * Delta) ∧
  (∀ Delta Jeff r0 : ℝ, 0 < Delta → 0 < r0 →
    (Jeff ≤ 0 ∨ (0 < Jeff ∧ Jeff ^ 4 < 1024 * Real.pi ^ 4 * Delta ^ 2 / 27)) →
    0 < eqEtaBarDeriv Delta Jeff r0)

/-- Statement 2: Exact Jacobian characteristic polynomial `det(lam*I - H) = p(lam)` (`L357-L364, L1068-L1070`),
    exact imaginary-axis split `Re[p(i*omega)], Im[p(i*omega)]` with corrected `P_1, P_2, P_3` and
    Hurwitz `H_3` identity (`L1074-L1104`), exact algebraic discrepancies for the two published
    Appendix A errata (`L1101` and `L1102-L1103`), and a concrete excitatory Hopf witness proving
    `P_3_exact = 1/8 > 0` (`omega* = 1/2`) while `P_3_printed < 0` and `P_2_exact != P_2_printed`. -/
def StatementCharPolyAndAppendixAErrata : Prop :=
  (∀ r0 v0 J alpha tauS tauA lam : ℝ, tauS ≠ 0 → tauA ≠ 0 →
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - singlePopJacobian r0 v0 J alpha tauS tauA).det =
      charPolyReal r0 v0 J alpha tauS tauA lam) ∧
  (∀ Delta J alpha tauS tauA r0 : ℝ, 0 < r0 → tauS ≠ 0 → tauA ≠ 0 →
    tauA * tauS * charPolyReal r0 (eqV Delta r0) J alpha tauS tauA 0 =
      2 * r0 * eqEtaBarDeriv Delta (J - alpha) r0) ∧
  (∀ r0 v0 J alpha tauS tauA omega : ℝ, 0 < tauS → 0 < tauA → v0 < 0 →
    appendixP3Denom v0 tauS tauA < 0 ∧
    (tauA * tauS) * (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).re =
      tauA * tauS * omega ^ 4 - appendixP1 r0 v0 tauS tauA * omega ^ 2 -
        appendixP2Exact r0 v0 J alpha tauS tauA / (4 * tauA * tauS) ∧
    (tauA * tauS) * (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).im =
      omega * appendixP3Denom v0 tauS tauA * (omega ^ 2 - 2 * appendixP3Exact r0 v0 J alpha tauS tauA) ∧
    (omega ^ 2 = 2 * appendixP3Exact r0 v0 J alpha tauS tauA →
      (tauA * tauS) * (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).re =
        -hurwitzH3 r0 v0 J alpha tauS tauA / (appendixP3Denom v0 tauS tauA) ^ 2)) ∧
  (∀ r0 v0 J alpha tauS tauA : ℝ,
    appendixP2Exact r0 v0 J alpha tauS tauA - appendixP2PrintedL1101 r0 J alpha tauS tauA =
      16 * tauA * tauS * (r0 ^ 2 - v0 ^ 2)) ∧
  (∀ r0 v0 J alpha tauS tauA : ℝ, appendixP3Denom v0 tauS tauA ≠ 0 →
    appendixP3Exact r0 v0 J alpha tauS tauA - appendixP3PrintedL1102 r0 v0 J alpha tauS tauA =
      2 * (v0 - r0) * (1 - (v0 + r0) * (tauA + tauS)) / appendixP3Denom v0 tauS tauA) ∧
  (let r0 : ℝ := 1 / Real.pi
   let v0 : ℝ := -1
   let Delta : ℝ := 2
   let etaBar : ℝ := 5 / 2
   let tauS : ℝ := 1
   let tauA : ℝ := 4
   let J : ℝ := (175 / 24 : ℝ) * Real.pi
   let alpha : ℝ := (235 / 24 : ℝ) * Real.pi
   0 < r0 ∧ 0 < J ∧ 0 < alpha ∧
   singlePopRHS Delta etaBar J alpha tauS tauA r0 v0 r0 (alpha * r0) = 0 ∧
   (∀ lam : ℂ, charPolyComplex r0 v0 J alpha tauS tauA lam =
     (4 * lam ^ 2 + 1) * (4 * lam ^ 2 + 21 * lam + 52) / 16) ∧
   appendixP3Exact r0 v0 J alpha tauS tauA = 1 / 8 ∧
   appendixP3PrintedL1102 r0 v0 J alpha tauS tauA < 0 ∧
   appendixP2Exact r0 v0 J alpha tauS tauA = -208 ∧
   appendixP2PrintedL1101 r0 J alpha tauS tauA ≠ appendixP2Exact r0 v0 J alpha tauS tauA)

/-- Statement 3: Zero-adaptation (`alpha = 0`) cubic decoupling, exact Routh-Hurwitz factorization,
    no-Hopf theorem for excitatory/uncoupled populations (`J >= 0`, `Sec. III.A` `L490, L538`),
    exact inhibitory Hopf locus with sharp bound `J < -4*pi*Delta*tau_s`, and exact Transverse
    Hopf bound `J_c > J_s + 4*pi*Delta*tau_s` for two excitatory populations (`Sec. III.B.2`, Fig. 6b). -/
def StatementNoAdaptHopfAndCouplingBound : Prop :=
  (∀ r0 v0 J tauS tauA : ℝ, ∀ lam : ℂ, tauS ≠ 0 → tauA ≠ 0 →
    ((tauA : ℂ) * (tauS : ℂ)) * charPolyComplex r0 v0 J 0 tauS tauA lam =
      (1 + lam * (tauA : ℂ)) * noAdaptCubicComplex r0 v0 J tauS lam) ∧
  (∀ r0 v0 J tauS : ℝ,
    let c3 := tauS
    let c2 := 1 - 4 * v0 * tauS
    let c1 := 4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0
    let c0 := 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0
    c2 * c1 - c3 * c0 =
      2 * J * r0 * tauS - 4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2)) ∧
  (∀ Delta r0 J tauS : ℝ, 0 < Delta → 0 < r0 → 0 < tauS → 0 ≤ J →
    ∀ omega : ℝ, omega ≠ 0 →
      noAdaptCubicComplex r0 (eqV Delta r0) J tauS ((omega : ℂ) * Complex.I) ≠ 0) ∧
  (∀ Delta r0 J tauS omega : ℝ, 0 < Delta → 0 < r0 → 0 < tauS → omega ≠ 0 →
    (noAdaptCubicComplex r0 (eqV Delta r0) J tauS ((omega : ℂ) * Complex.I) = 0 ↔
      omega ^ 2 = 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * eqV Delta r0 ^ 2 - 4 * eqV Delta r0 / tauS ∧
      J = -4 * Real.pi * Delta * tauS -
        (Delta / (Real.pi * r0 ^ 2 * tauS)) * (1 + Delta * tauS / (Real.pi * r0)) ^ 2)) ∧
  (∀ Delta r0 J tauS omega : ℝ, 0 < Delta → 0 < r0 → 0 < tauS → omega ≠ 0 →
    noAdaptCubicComplex r0 (eqV Delta r0) J tauS ((omega : ℂ) * Complex.I) = 0 →
    J < -4 * Real.pi * Delta * tauS) ∧
  (∀ Delta r0 Js Jc tauS omega : ℝ, 0 < Delta → 0 < r0 → 0 < tauS → omega ≠ 0 →
    noAdaptCubicComplex r0 (eqV Delta r0) (Js - Jc) tauS ((omega : ℂ) * Complex.I) = 0 →
    Js + 4 * Real.pi * Delta * tauS < Jc)

/-- Statement 4: Exact Bogdanov-Takens (double-zero) identities and necessary timescale/coupling
    window `alpha < J < (tau_a/tau_s)*alpha` (hence `alpha > 0` and `tau_a > tau_s`), exact
    closed-form parametrization of the 4D Hopf manifold for `tau_a != tau_s`, and exact 3D
    effective-coupling reduction (`J_eff = J - alpha`) when `tau_a = tau_s`. -/
def StatementSFABogdanovTakensAndHopfManifold : Prop :=
  (∀ r0 v0 J alpha tauS tauA : ℝ, tauS ≠ 0 → tauA ≠ 0 →
    HasDerivAt (charPolyReal r0 v0 J alpha tauS tauA)
      (charPolyDeriv0Scaled r0 v0 J alpha tauS tauA / (tauA * tauS)) 0 ∧
    charPolyDeriv0Scaled r0 v0 J alpha tauS tauA -
      (tauA + tauS) * charPoly0Scaled r0 v0 J alpha =
      2 * (J * r0 * tauS - alpha * r0 * tauA - 2 * v0) ∧
    charPolyDeriv0Scaled r0 v0 J alpha tauS tauA -
      tauA * charPoly0Scaled r0 v0 J alpha =
      2 * (alpha * r0 * (tauS - tauA) + 2 * Real.pi ^ 2 * r0 ^ 2 * tauS +
        2 * v0 ^ 2 * tauS - 2 * v0)) ∧
  (∀ Delta r0 J alpha tauS tauA : ℝ,
    0 < Delta → 0 < r0 → 0 < tauS → 0 < tauA → 0 ≤ alpha →
    charPoly0Scaled r0 (eqV Delta r0) J alpha = 0 →
    charPolyDeriv0Scaled r0 (eqV Delta r0) J alpha tauS tauA = 0 →
    0 < alpha ∧ tauS < tauA ∧ alpha < J ∧ J < (tauA / tauS) * alpha) ∧
  (∀ r0 v0 J alpha tauS tauA omega : ℝ,
    0 < tauS → 0 < tauA → tauA ≠ tauS → omega ≠ 0 →
    (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I) = 0 ↔
      J * r0 = (1 + omega ^ 2 * tauS ^ 2) *
        (4 * Real.pi ^ 2 * r0 ^ 2 * tauA + 4 * v0 ^ 2 * tauA - 4 * v0 - omega ^ 2 * tauA) /
        (2 * (tauA - tauS)) ∧
      alpha * r0 = (1 + omega ^ 2 * tauA ^ 2) *
        (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 - omega ^ 2 * tauS) /
        (2 * (tauA - tauS)))) ∧
  (∀ r0 v0 J alpha tau : ℝ, ∀ lam : ℂ, tau ≠ 0 →
    ((tau : ℂ) ^ 2) * charPolyComplex r0 v0 J alpha tau tau lam =
      (1 + lam * (tau : ℂ)) * noAdaptCubicComplex r0 v0 (J - alpha) tau lam)

/-- Statement 5: Two symmetrically coupled 8D neural masses (`L301-L327`): population-swap
    equivariance, exact longitudinal/transverse coordinate change and symmetric-manifold invariance,
    exact `8 x 8` block-diagonalization into `H_l(J_s + J_c)` and `H_t(J_s - J_c)` with
    characteristic-polynomial factorization, inhibitory TLP symmetry-breaking criterion `|J_c| > |J_s|`
    (`L619, L964`), and verbatim refutation of BOTH Section II published errata:
    `Eq. (eq:long_sym_sys)` (`L336-L338`) and `Eq. (eq:mat_longitudinal)` (`L400-L407`). -/
def StatementTwoPopBlockDiagAndPublishedErrata : Prop :=
  (∀ Delta etaBar Js Jc alpha tauS tauA : ℝ, ∀ x : Fin 4 ⊕ Fin 4 → ℝ,
    twoPopRHS Delta etaBar Js Jc alpha tauS tauA (popSwap x) =
      popSwap (twoPopRHS Delta etaBar Js Jc alpha tauS tauA x)) ∧
  (ltTransform * ltTransformInv = 1 ∧ ltTransformInv * ltTransform = 1) ∧
  (∀ Delta etaBar Js Jc alpha tauS tauA : ℝ, ∀ yl : Fin 4 → ℝ,
    let xSym : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim yl yl
    let Fsym := twoPopRHS Delta etaBar Js Jc alpha tauS tauA xSym
    (ltTransform.mulVec Fsym ∘ Sum.inl) =
      singlePopRHS Delta etaBar (Js + Jc) alpha tauS tauA (yl 0) (yl 1) (yl 2) (yl 3) ∧
    (ltTransform.mulVec Fsym ∘ Sum.inr) = 0) ∧
  (∀ rl vl Js Jc alpha tauS tauA : ℝ,
    ltTransform * twoPopSymJacobian rl vl Js Jc alpha tauS tauA * ltTransformInv =
      Matrix.fromBlocks
        (singlePopJacobian rl vl (Js + Jc) alpha tauS tauA) 0
        0 (singlePopJacobian rl vl (Js - Jc) alpha tauS tauA) ∧
    ∀ lam : ℝ,
      (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
        twoPopSymJacobian rl vl Js Jc alpha tauS tauA).det =
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        singlePopJacobian rl vl (Js + Jc) alpha tauS tauA).det *
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        singlePopJacobian rl vl (Js - Jc) alpha tauS tauA).det) ∧
  (∀ Delta rl Js Jc alpha tauS tauA : ℝ,
    0 < Delta → 0 < rl → 0 < tauS → 0 < tauA → 0 ≤ alpha → Js < 0 → Jc < 0 →
    (singlePopJacobian rl (eqV Delta rl) (Js - Jc) alpha tauS tauA).det = 0 →
    |Js| < |Jc| ∧ (|Jc| - |Js| - alpha) ^ 4 ≥ 1024 * Real.pi ^ 4 * Delta ^ 2 / 27) ∧
  (∀ Delta etaBar Js Jc alpha tauS tauA rl vl sl Al : ℝ,
    longitudinalRHSPrintedL335 Delta Js Jc alpha tauS tauA rl vl sl Al 1 -
      singlePopRHS Delta etaBar (Js + Jc) alpha tauS tauA rl vl sl Al 1 = 1 - etaBar ∧
    longitudinalRHSPrintedL335 Delta Js Jc alpha tauS tauA rl vl sl Al 2 =
      -singlePopRHS Delta etaBar (Js + Jc) alpha tauS tauA rl vl sl Al 2 ∧
    longitudinalRHSPrintedL335 Delta Js Jc alpha tauS tauA rl vl sl Al 3 =
      -singlePopRHS Delta etaBar (Js + Jc) alpha tauS tauA rl vl sl Al 3) ∧
  (∀ rl vl Jeff alpha tauS tauA lam : ℝ, tauS ≠ 0 → tauA ≠ 0 →
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - singlePopJacobian rl vl Jeff alpha tauS tauA).det -
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        twoPopBlockJacobianPrintedL401 rl vl Jeff alpha tauS tauA).det =
      2 * alpha * rl * (tauA - 1) * (1 + lam * tauS) / (tauA ^ 2 * tauS) ∧
    (singlePopJacobian rl vl Jeff alpha tauS tauA).det -
      (twoPopBlockJacobianPrintedL401 rl vl Jeff alpha tauS tauA).det =
      2 * alpha * rl * (tauA - 1) / (tauA ^ 2 * tauS) ∧
    (twoPopBlockJacobianPrintedL401 0 0 Jeff alpha tauS tauA).det = 0)

theorem nonvacuous :
    ∃ r0 v0 Delta etaBar tauS tauA J alpha : ℝ,
      0 < r0 ∧ 0 < Delta ∧ 0 < tauS ∧ 0 < tauA ∧ 0 < J ∧ 0 < alpha ∧
      singlePopRHS Delta etaBar J alpha tauS tauA r0 v0 r0 (alpha * r0) = 0 ∧
      appendixP3Exact r0 v0 J alpha tauS tauA = 1 / 8 := by
  refine ⟨1 / Real.pi, -1, 2, 5 / 2, 1, 4, (175 / 24 : ℝ) * Real.pi, (235 / 24 : ℝ) * Real.pi,
    by positivity, by norm_num, by norm_num, by norm_num, by positivity, by positivity, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [singlePopRHS, Pi.zero_apply]
      field_simp [Real.pi_ne_zero]
      ring
    · simp only [singlePopRHS, Pi.zero_apply]
      field_simp [Real.pi_ne_zero]
      ring
    · simp only [singlePopRHS, Pi.zero_apply]
      ring
    · simp only [singlePopRHS, Pi.zero_apply]
      ring
  · unfold appendixP3Exact appendixP3Denom
    field_simp [Real.pi_ne_zero]
    ring

end BioProblems.NextGenNeuralMassAdaptation
