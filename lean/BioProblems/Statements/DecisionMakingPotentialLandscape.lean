import Mathlib

/-!
# Quantifying the Landscape of Decision Making From Spiking Neural Networks

Formal specification for Leijun Ye and Chunhe Li (2021),
*Frontiers in Computational Neuroscience* 15:740601
(DOI:10.3389/fncom.2021.740601, PMID:34776914, PMC8581041).

Encodes:
1. Conductance-based Wang (2002) AMPA/NMDA/GABA spiking decision-making network
   (Section 2, Section 4.1, Table 1, Eqs. `(1)`–`(4)`): Amit–Brunel Hebbian weight balance
   `w_- = 1 - f(w_+ - 1)/(1 - f)`, exact spectral decomposition of the `3 × 3` excitatory
   and `4 × 4` E–I population drive matrices (spontaneous invariance, winner-take-all
   decoupling from `NS` and `I`, and strict mode hierarchy `0 < lambda_DU < lambda_WTA < 1`),
   LIF subthreshold membrane invariance, stimulus coherence bias `mu_1 = mu(1 + c)`,
   `mu_2 = mu(1 - c)`, and Jahr–Stevens `Mg^{2+}` voltage-gated NMDA block exhibiting
   strictly negative slope conductance across the entire subthreshold LIF interval
   `[-70, -50] mV` and an N-shaped `I–V` extremum in `(-50, -16) mV`.
2. Continuous-time NMDA synaptic gating ODE (Eq. `(5)`): exact integrating-factor proof of
   positive invariance `s(t) ∈ [0, 1]` and strict sub-unity bound `s(t) < 1` for all `t > 0`
   under non-autonomous inter-spike glutamate decay `x(t) = x_0 exp(-t/tau_r)`, saturating
   mean-field steady state `s_NMDA^*(nu) = alpha tau_r tau_d nu / (1 + alpha tau_r tau_d nu)`
   with Wang (2002) calibration `alpha tau_r = 1`, `alpha tau_r tau_d = 100 ms`, global
   exponential convergence, and unboundedness contrast with linear AMPA/GABA gating
   `s_lin^+(T, tau) = (1 - exp(-T/tau))^{-1} > 1`.
3. Non-equilibrium Fokker–Planck potential landscape, curl flux, barrier heights, and
   Onsager–Machlup path-integral action (Sections 2.1, 2.3, 4.2, 4.3, Eq. `(8)`): exact
   steady-state force–flux decomposition `F = -D grad U + J_ss / P_ss` for `U = -ln P_ss`,
   canonical 2D divergence-free rotational curl-flux witness (`div J_ss = 0`, `J_ss · grad U = 0`,
   strictly positive entropy production), saddle-cancellation theorem for the relative barrier
   height `RB_1 = BH_1 - BH_2 = U_2 - U_1 = ln(P_1 / P_2)` vs Kramers MFPT scaling,
   Onsager–Machlup forward–backward action asymmetry splitting upper/lower semicircular paths
   by `pi omega R^2 / D` whenever `omega ≠ 0` (irreversibility iff broken detailed balance),
   and convexity/reversibility of the Eq. `(8)` empirical average transition path.
4. Discrete coarse-grained trajectory probability flux (Section 4.2, Eqs. `(6)`–`(7)`):
   exact edge-rate antisymmetry, detailed-balance vanishing, general Trajectory Kirchhoff
   Conservation Law on `ℤ × ℤ` (exact zero discrete divergence for every closed nearest-neighbor
   lattice path and `O(1/t_total)` boundary residual for arbitrary open paths), and exact
   zero-divergence nonzero-circulation 4-cell plaquette witness.
5. Verbatim audit of two published Methods errata in Section 4.2:
   - Inline formula `M7` for relative Euclidean distance `sigma`: places the square outside
     the sum `(∑ P^t)^2` (and omits the bin index `ij` on `P^t`) instead of `∑ (P_{ij}^t)^2`,
     collapsing to absolute `l_2` distance on normalized histograms, strictly underestimating
     true relative `l_2` distance by `1 / ‖P‖_2 ∈ (1, sqrt(M)]`, and falsely passing the
     paper's `sigma < 0.06%` steady-state threshold (`0.05% < 0.06%` printed vs `0.50%` exact
     on an explicit `10 × 10` normalized distribution witness).
   - Eq. `(6)` (`E6`, `M10`) for discrete probability flux `J(x_alpha)` on rectangular
     `N_1 × N_2` boxes: omits the inverse face-length factors `1/Delta r_2` and `1/Delta r_1`
     of Battle et al. (2016), distorting current direction by the aspect ratio `Delta r_1 / Delta r_2`
     and violating continuum divergence-freeness on Kirchhoff-balanced rectangular cells
     whenever `Delta r_1 ≠ Delta r_2` (exact divergence `0` vs printed `-1/2` at
     `Delta r_1 = 2, Delta r_2 = 1`).
-/

namespace BioProblems.DecisionMakingPotentialLandscape

/-! ### Section 1: Wang (2002) Hebbian Connectivity, LIF Membrane, and NMDA Mg²⁺ Block -/

/-- Repressed synaptic weight `w_- = 1 - f(w_+ - 1)/(1 - f)` preserving spontaneous recurrent
    excitatory drive (Section 4.1; Amit & Brunel 1997; Wang 2002). -/
noncomputable def hebbianWeightMinus (f wp : ℝ) : ℝ :=
  1 - f * (wp - 1) / (1 - f)

/-- `3 × 3` population-weighted excitatory recurrent drive matrix on `(S_1, S_2, NS)`
    with population fractions `(f, f, 1 - 2f)` (Section 4.1, Table 1). -/
noncomputable def excitatoryDriveMat (f wp : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let wm := hebbianWeightMinus f wp
  !![f * wp, f * wm, (1 - 2 * f) * wm;
     f * wm, f * wp, (1 - 2 * f) * wm;
     f, f, 1 - 2 * f]

/-- Full `4 × 4` E–I population coupling matrix on `(S_1, S_2, NS, I)` with uniform
    inhibitory feedback `kEI` and E→I / I→I couplings `kIE`, `kII` (Section 4.1, Table 1). -/
noncomputable def fullEIDriveMat (f wp kEI kIE kII : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let wm := hebbianWeightMinus f wp
  !![f * wp, f * wm, (1 - 2 * f) * wm, -kEI;
     f * wm, f * wp, (1 - 2 * f) * wm, -kEI;
     f, f, 1 - 2 * f, -kEI;
     kIE * f, kIE * f, kIE * (1 - 2 * f), -kII]

/-- Antisymmetric winner-take-all eigenvalue `lambda_WTA = f(w_+ - 1)/(1 - f) = 1 - w_-`. -/
noncomputable def wtaEigenval (f wp : ℝ) : ℝ :=
  f * (wp - 1) / (1 - f)

/-- Symmetric selective co-activation ("double-up") eigenvalue `lambda_DU = (1 - 2f) lambda_WTA`. -/
noncomputable def doubleUpEigenval (f wp : ℝ) : ℝ :=
  (1 - 2 * f) * wtaEigenval f wp

/-- Uniform spontaneous excitatory eigenvector `(1, 1, 1)^T`. -/
def spontaneousVec : Fin 3 → ℝ := ![1, 1, 1]

/-- Antisymmetric decision eigenvector `(1, -1, 0)^T` in `(S_1, S_2, NS)`. -/
def wtaVec3 : Fin 3 → ℝ := ![1, -1, 0]

/-- Antisymmetric decision eigenvector `(1, -1, 0, 0)^T` in `(S_1, S_2, NS, I)`. -/
def wtaVec4 : Fin 4 → ℝ := ![1, -1, 0, 0]

/-- Selective vs non-selective ("double-up") eigenvector `(-(1 - 2f) w_-, -(1 - 2f) w_-, 2f)^T`. -/
noncomputable def doubleUpVec (f wp : ℝ) : Fin 3 → ℝ :=
  ![-(1 - 2 * f) * hebbianWeightMinus f wp, -(1 - 2 * f) * hebbianWeightMinus f wp, 2 * f]

/-- Sensory Poisson stimulus rate `mu_1 = mu (1 + c)` to selective pool `S_1` (Section 2). -/
def stimulusRate1 (mu c : ℝ) : ℝ := mu * (1 + c)

/-- Sensory Poisson stimulus rate `mu_2 = mu (1 - c)` to selective pool `S_2` (Section 2). -/
def stimulusRate2 (mu c : ℝ) : ℝ := mu * (1 - c)

/-- Effective steady-state membrane potential `V_inf` of the conductance-based LIF Eq. `(1)`. -/
noncomputable def lifEquilibriumPotential (gL gE gI VL VE VI : ℝ) : ℝ :=
  (gL * VL + gE * VE + gI * VI) / (gL + gE + gI)

/-- Jahr–Stevens `Mg^{2+}` voltage-gated NMDA block factor
    `B(Mg, V) = (1 + (Mg / 3.57) exp(-0.062 V))^{-1}` (Eq. `(4)`). -/
noncomputable def nmdaMgBlock (Mg V : ℝ) : ℝ :=
  (1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V))⁻¹

/-- Unit-conductance NMDA current `i_NMDA(Mg, V) = (V - V_E) B(Mg, V)` at `V_E = 0 mV` (Eq. `(4)`). -/
noncomputable def nmdaUnitCurrent (Mg V : ℝ) : ℝ :=
  V * nmdaMgBlock Mg V

/-- Analytical derivative `d(i_NMDA)/dV` (unit-conductance NMDA slope conductance). -/
noncomputable def nmdaSlopeConductance (Mg V : ℝ) : ℝ :=
  (1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) * (1 + (62 / 1000 : ℝ) * V)) /
    (1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V)) ^ 2

/-! ### Section 2: NMDA Gating Dynamics and Linear AMPA/GABA Comparison -/

/-- Exact integrating factor `mu(t) = exp(t/tau_d + alpha tau_r x_0 (1 - exp(-t/tau_r)))`
    for the non-autonomous inter-spike NMDA gating ODE (Eq. `(5)`). -/
noncomputable def nmdaIntegratingFactor (td tr alpha x0 t : ℝ) : ℝ :=
  Real.exp (t / td + alpha * tr * x0 * (1 - Real.exp (-t / tr)))

/-- Mean-field NMDA open-channel steady state `s_NMDA^*(nu) = alpha tau_r tau_d nu / (1 + alpha tau_r tau_d nu)`. -/
noncomputable def nmdaMeanFieldSteady (alpha tr td nu : ℝ) : ℝ :=
  (alpha * tr * td * nu) / (1 + alpha * tr * td * nu)

/-- Exact post-spike periodic steady-state peak `(1 - exp(-T / tau))^{-1}` of the linear
    AMPA/GABA gating ODE `ds/dt = -s/tau + sum_k delta(t - kT)` (Eq. `(5)`). -/
noncomputable def linearSynapsePeriodicPeak (T tau : ℝ) : ℝ :=
  (1 - Real.exp (-T / tau))⁻¹

/-! ### Section 3: Potential Landscape, Fokker–Planck Flux, Barriers, and Onsager–Machlup Action -/

/-- Dimensionless potential landscape `U = -ln P_ss` (Sections 2.1, 4.2). -/
noncomputable def potentialLandscape (p : ℝ) : ℝ := -Real.log p

/-- Barrier height `BH = U_saddle - U_min` (Section 2.3). -/
noncomputable def barrierHeight (Ps Pmin : ℝ) : ℝ :=
  potentialLandscape Ps - potentialLandscape Pmin

/-- Relative barrier height `RB_1 = BH_1 - BH_2` between attractors 1 and 2 (Section 2.3). -/
noncomputable def relativeBarrierHeight (Ps P1 P2 : ℝ) : ℝ :=
  barrierHeight Ps P1 - barrierHeight Ps P2

/-- Kramers escape time scaling `tau = tau_0 exp(BH / D)`. -/
noncomputable def kramersMFPT (tau0 D BH : ℝ) : ℝ :=
  tau0 * Real.exp (BH / D)

/-- Fokker–Planck steady-state probability flux vector `J_ss = F P_ss - D grad P_ss`. -/
def fpFluxVec (D P F1 F2 dP1 dP2 : ℝ) : ℝ × ℝ :=
  (F1 * P - D * dP1, F2 * P - D * dP2)

/-- Canonical 2D isotropic Gaussian steady-state density `P_ss(x_1, x_2) = (a / (2 pi)) exp(-a (x_1^2 + x_2^2) / 2)`. -/
noncomputable def rotDensity (a x1 x2 : ℝ) : ℝ :=
  (a / (2 * Real.pi)) * Real.exp (-a * (x1 ^ 2 + x2 ^ 2) / 2)

/-- Canonical 2D non-equilibrium rotational drift `F(x_1, x_2) = (-D a x_1 - omega x_2, -D a x_2 + omega x_1)`. -/
def rotDrift (D a omega x1 x2 : ℝ) : ℝ × ℝ :=
  (-D * a * x1 - omega * x2, -D * a * x2 + omega * x1)

/-- Canonical 2D curl probability flux `J_ss(x_1, x_2) = (-omega x_2, omega x_1) P_ss(x_1, x_2)`. -/
noncomputable def rotFlux (a omega x1 x2 : ℝ) : ℝ × ℝ :=
  (-omega * x2 * rotDensity a x1 x2, omega * x1 * rotDensity a x1 x2)

/-- Local non-equilibrium entropy production rate density `‖J_ss‖^2 / (D P_ss)`. -/
noncomputable def rotEntropyProd (D a omega x1 x2 : ℝ) : ℝ :=
  ((rotFlux a omega x1 x2).1 ^ 2 + (rotFlux a omega x1 x2).2 ^ 2) / (D * rotDensity a x1 x2)

/-- 2D Onsager–Machlup / Freidlin–Wentzell action Lagrangian density `‖v - F‖^2 / (4 D)`. -/
noncomputable def omLagrangian (D F1 F2 v1 v2 : ℝ) : ℝ :=
  ((v1 - F1) ^ 2 + (v2 - F2) ^ 2) / (4 * D)

/-- Upper semicircular path `phi_+(theta) = (-R cos theta, R sin theta)` from `(-R, 0)` to `(R, 0)`. -/
noncomputable def semiUpper (R theta : ℝ) : ℝ × ℝ :=
  (-R * Real.cos theta, R * Real.sin theta)

/-- Velocity `phi_+'(theta) = (R sin theta, R cos theta)` of the upper semicircular path. -/
noncomputable def semiUpperVel (R theta : ℝ) : ℝ × ℝ :=
  (R * Real.sin theta, R * Real.cos theta)

/-- Lower semicircular path `phi_-(theta) = (-R cos theta, -R sin theta)` from `(-R, 0)` to `(R, 0)`. -/
noncomputable def semiLower (R theta : ℝ) : ℝ × ℝ :=
  (-R * Real.cos theta, -R * Real.sin theta)

/-- Velocity `phi_-'(theta) = (R sin theta, -R cos theta)` of the lower semicircular path. -/
noncomputable def semiLowerVel (R theta : ℝ) : ℝ × ℝ :=
  (R * Real.sin theta, -R * Real.cos theta)

/-- Empirical average transition path `psi_{ij}(t) = (1/K) sum_{k=1}^K phi_k(t)` (Eq. `(8)`). -/
noncomputable def avgTransitionPath {K : ℕ} (phi : Fin K → ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((∑ k : Fin K, (phi k t).1) / (K : ℝ), (∑ k : Fin K, (phi k t).2) / (K : ℝ))

/-! ### Section 4: Discrete Coarse-Grained Trajectory Flux (Eqs. `(6)`–`(7)`) -/

/-- Adjacent grid cell `+1` along `r_1`. -/
def stepRight (α : ℤ × ℤ) : ℤ × ℤ := (α.1 + 1, α.2)

/-- Adjacent grid cell `-1` along `r_1`. -/
def stepLeft (α : ℤ × ℤ) : ℤ × ℤ := (α.1 - 1, α.2)

/-- Adjacent grid cell `+1` along `r_2`. -/
def stepUp (α : ℤ × ℤ) : ℤ × ℤ := (α.1, α.2 + 1)

/-- Adjacent grid cell `-1` along `r_2`. -/
def stepDown (α : ℤ × ℤ) : ℤ × ℤ := (α.1, α.2 - 1)

/-- Nearest-neighbor adjacency predicate on the coarse-grained 2D firing-rate lattice. -/
def IsAdjacent (α β : ℤ × ℤ) : Prop :=
  β = stepRight α ∨ β = stepLeft α ∨ β = stepUp α ∨ β = stepDown α

/-- Nearest-neighbor lattice trajectory of `L` discrete steps (after linear interpolation, Section 4.2). -/
def IsLatticePath (L : ℕ) (γ : ℕ → ℤ × ℤ) : Prop :=
  ∀ m : ℕ, m < L → IsAdjacent (γ m) (γ (m + 1))

/-- Empirical directed transition count `N_{alpha, beta}` along an `L`-step trajectory `gamma`. -/
def trajCount (L : ℕ) (γ : ℕ → ℤ × ℤ) (α β : ℤ × ℤ) : ℝ :=
  ∑ m ∈ Finset.range L, if γ m = α ∧ γ (m + 1) = β then (1 : ℝ) else 0

/-- Net edge transition rate `w_{alpha, beta} = (N_{alpha, beta} - N_{beta, alpha}) / t_total` (Eq. `(7)`). -/
noncomputable def netTransitionRate (N : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (tTotal : ℝ) (α β : ℤ × ℤ) : ℝ :=
  (N α β - N β α) / tTotal

/-- Discrete Kirchhoff divergence (net outflow minus inflow) at lattice box `alpha`. -/
def discreteKirchhoffDiv (w : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (α : ℤ × ℤ) : ℝ :=
  (w α (stepRight α) - w (stepLeft α) α) + (w α (stepUp α) - w (stepDown α) α)

/-- Canonical counterclockwise 4-cell closed plaquette loop `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)`. -/
def plaquettePath (m : ℕ) : ℤ × ℤ :=
  match m % 4 with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | _ => (0, 1)

/-! ### Section 5: Published Methods Errata Audit (`M7` and Eq. `(6)` `E6`) -/

/-- Verbatim printed Section 4.2 inline formula `M7` (with bin index `ij` restored, keeping the
    erroneous outer square `(∑ P_k)^2` in the denominator instead of `∑ P_k^2`). -/
noncomputable def sigmaPrintedM7 {M : ℕ} (Q P : Fin M → ℝ) : ℝ :=
  Real.sqrt ((∑ k : Fin M, (Q k - P k) ^ 2) / (∑ k : Fin M, P k) ^ 2)

/-- Corrected relative Euclidean distance `‖Q - P‖_2 / ‖P‖_2 = sqrt(∑ (Q_k - P_k)^2 / ∑ P_k^2)`. -/
noncomputable def sigmaExactRelL2 {M : ℕ} (Q P : Fin M → ℝ) : ℝ :=
  Real.sqrt ((∑ k : Fin M, (Q k - P k) ^ 2) / (∑ k : Fin M, P k ^ 2))

/-- Uniform reference probability distribution `P_k = 1/100` on a `10 × 10` grid (`M = 100`). -/
noncomputable def errataWitnessP : Fin 100 → ℝ := fun _ => (1 / 100 : ℝ)

/-- Normalized perturbed distribution `Q` on a `10 × 10` grid differing by `± 1/12000` on 36 bins. -/
noncomputable def errataWitnessQ : Fin 100 → ℝ :=
  fun k =>
    if k.val < 18 then (1 / 100 : ℝ) + (1 / 12000 : ℝ)
    else if k.val < 36 then (1 / 100 : ℝ) - (1 / 12000 : ℝ)
    else (1 / 100 : ℝ)

/-- Verbatim printed Eq. `(6)` (`E6`, `M10`) cell-centered rate vector (omitting `1/Delta r_2`, `1/Delta r_1`). -/
noncomputable def fluxPrintedE6 (wIn1 wOut1 wIn2 wOut2 : ℝ) : ℝ × ℝ :=
  ((wIn1 + wOut1) / 2, (wIn2 + wOut2) / 2)

/-- Corrected Battle et al. (2016) probability current density on a rectangular box `Delta r_1 × Delta r_2`. -/
noncomputable def fluxExactRect (dr1 dr2 wIn1 wOut1 wIn2 wOut2 : ℝ) : ℝ × ℝ :=
  ((wIn1 + wOut1) / (2 * dr2), (wIn2 + wOut2) / (2 * dr1))

/-- Physical staggered divergence of the corrected rectangular-box probability current density. -/
noncomputable def physicalDivExact (dr1 dr2 wIn1 wOut1 wIn2 wOut2 : ℝ) : ℝ :=
  ((wOut1 / dr2) - (wIn1 / dr2)) / dr1 + ((wOut2 / dr1) - (wIn2 / dr1)) / dr2

/-- Physical staggered divergence obtained if verbatim printed Eq. `(6)` rates are treated as flux density. -/
noncomputable def physicalDivPrintedE6 (dr1 dr2 wIn1 wOut1 wIn2 wOut2 : ℝ) : ℝ :=
  (wOut1 - wIn1) / dr1 + (wOut2 - wIn2) / dr2

/-! ### The 5 Substantive Theorem Statements -/

/-- Statement 1: Wang (2002) Hebbian weight balance, exact `3 × 3` and `4 × 4` spectral
    decomposition (`lambda_DU < lambda_WTA < 1`, spontaneous invariance, and winner-take-all
    decoupling from inhibition), LIF subthreshold invariance & stimulus bias, and Jahr–Stevens
    `Mg^{2+}` NMDA block with strictly negative slope conductance across `[-70, -50] mV`
    and an N-shaped `I–V` peak in `(-50, -16) mV` (Sections 2, 4.1, Table 1, Eqs. `(1)`–`(4)`). -/
def StatementHebbianConnectivityAndNMDABlock : Prop :=
  (∀ f wp : ℝ, f ≠ 1 →
    f * wp + f * hebbianWeightMinus f wp + (1 - 2 * f) * hebbianWeightMinus f wp = 1 ∧
    (excitatoryDriveMat f wp).mulVec spontaneousVec = spontaneousVec ∧
    (excitatoryDriveMat f wp).mulVec wtaVec3 = wtaEigenval f wp • wtaVec3 ∧
    (excitatoryDriveMat f wp).mulVec (doubleUpVec f wp) =
      doubleUpEigenval f wp • doubleUpVec f wp ∧
    wtaEigenval f wp = 1 - hebbianWeightMinus f wp ∧
    ∀ kEI kIE kII : ℝ,
      (fullEIDriveMat f wp kEI kIE kII).mulVec wtaVec4 = wtaEigenval f wp • wtaVec4) ∧
  (∀ f wp : ℝ, 0 < f → f < 1 / 2 →
    ((1 < wp ∧ wp < f⁻¹) ↔ (0 < hebbianWeightMinus f wp ∧ hebbianWeightMinus f wp < 1)) ∧
    (1 < wp → wp < f⁻¹ →
      0 < doubleUpEigenval f wp ∧ doubleUpEigenval f wp < wtaEigenval f wp ∧
      wtaEigenval f wp < 1)) ∧
  (∀ f wp1 wp2 : ℝ, 0 < f → f < 1 / 2 → wp1 < wp2 →
    wtaEigenval f wp1 < wtaEigenval f wp2 ∧
    doubleUpEigenval f wp1 < doubleUpEigenval f wp2) ∧
  (∀ mu c : ℝ, 0 < mu → 0 < c → c ≤ 1 →
    stimulusRate1 mu c + stimulusRate2 mu c = 2 * mu ∧
    stimulusRate1 mu c - stimulusRate2 mu c = 2 * mu * c ∧
    0 ≤ stimulusRate2 mu c ∧ stimulusRate2 mu c < stimulusRate1 mu c) ∧
  (∀ gL gE gI VL VE : ℝ, 0 < gL → 0 ≤ gE → 0 ≤ gI → VL < VE →
    VL ≤ lifEquilibriumPotential gL gE gI VL VE VL ∧
    lifEquilibriumPotential gL gE gI VL VE VL < VE) ∧
  (∀ Mg V : ℝ, 0 < Mg →
    0 < nmdaMgBlock Mg V ∧ nmdaMgBlock Mg V < 1 ∧
    HasDerivAt (nmdaUnitCurrent Mg) (nmdaSlopeConductance Mg V) V ∧
    (∀ V2 : ℝ, V < V2 → nmdaMgBlock Mg V < nmdaMgBlock Mg V2) ∧
    (∀ Mg2 : ℝ, Mg < Mg2 → nmdaMgBlock Mg2 V < nmdaMgBlock Mg V)) ∧
  ((∀ V : ℝ, -70 ≤ V → V ≤ -50 → nmdaSlopeConductance 1 V < 0) ∧
   (∀ Mg V : ℝ, 0 < Mg → -(500 / 31 : ℝ) ≤ V → 0 < nmdaSlopeConductance Mg V) ∧
   ∃ Vstar : ℝ, -50 < Vstar ∧ Vstar < -16 ∧ nmdaSlopeConductance 1 Vstar = 0)

/-- Statement 2: Exact continuous-time invariance `s(t) ∈ [0, 1]` and strict sub-unity bound
    `s(t) < 1` (`t > 0`) for the non-autonomous inter-spike NMDA gating ODE (Eq. `(5)`),
    mean-field saturating steady state with Wang (2002) calibration `alpha tau_r = 1`,
    `alpha tau_r tau_d = 100 ms`, strict monotonicity, concavity, global exponential relaxation,
    and unboundedness contrast with linear AMPA/GABA gating `s_lin^+(T, tau) > 1`. -/
def StatementNMDAGatingInvarianceAndKinetics : Prop :=
  (∀ (td tr alpha x0 : ℝ) (s : ℝ → ℝ),
    0 < td → 0 < tr → 0 < alpha → 0 ≤ x0 →
    0 ≤ s 0 → s 0 ≤ 1 →
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt s (-s t / td + alpha * x0 * Real.exp (-t / tr) * (1 - s t)) t) →
    ∀ t : ℝ, 0 ≤ t →
      0 ≤ s t ∧ s t ≤ 1 ∧
      s 0 / nmdaIntegratingFactor td tr alpha x0 t ≤ s t ∧
      (1 - s 0) / nmdaIntegratingFactor td tr alpha x0 t ≤ 1 - s t ∧
      (0 < t → s t < 1) ∧
      (0 < x0 → 0 < t → 0 < s t)) ∧
  (∀ alpha tr td nu : ℝ, 0 < alpha → 0 < tr → 0 < td → 0 ≤ nu →
    let sStar := nmdaMeanFieldSteady alpha tr td nu
    0 ≤ sStar ∧ sStar < 1 ∧
    -sStar / td + alpha * (nu * tr) * (1 - sStar) = 0 ∧
    (∀ nu2 : ℝ, nu < nu2 → sStar < nmdaMeanFieldSteady alpha tr td nu2) ∧
    (∀ nu1 nu2 lam : ℝ, 0 ≤ nu1 → 0 ≤ nu2 → 0 ≤ lam → lam ≤ 1 →
      lam * nmdaMeanFieldSteady alpha tr td nu1 +
        (1 - lam) * nmdaMeanFieldSteady alpha tr td nu2 ≤
        nmdaMeanFieldSteady alpha tr td (lam * nu1 + (1 - lam) * nu2))) ∧
  (∀ nu : ℝ, 0 ≤ nu →
    nmdaMeanFieldSteady (1 / 2) 2 100 nu = 100 * nu / (1 + 100 * nu)) ∧
  (∀ (td alpha xbar : ℝ) (s : ℝ → ℝ),
    0 < td → 0 < alpha → 0 ≤ xbar →
    (∀ t : ℝ, HasDerivAt s (-s t / td + alpha * xbar * (1 - s t)) t) →
    let sStar := (alpha * xbar * td) / (1 + alpha * xbar * td)
    ∀ t : ℝ, s t - sStar = (s 0 - sStar) * Real.exp (-(1 / td + alpha * xbar) * t)) ∧
  (∀ T tau : ℝ, 0 < T → 0 < tau →
    1 < linearSynapsePeriodicPeak T tau ∧
    linearSynapsePeriodicPeak T tau * Real.exp (-T / tau) + 1 =
      linearSynapsePeriodicPeak T tau ∧
    1 < 1 + Real.exp (-T / tau))

/-- Statement 3: Fokker–Planck steady-state force–flux decomposition `F = -D grad U + J_ss / P_ss`,
    canonical 2D divergence-free curl-flux witness (`div J_ss = 0`, `J_ss · grad U = 0`, positive
    entropy production), saddle-cancellation theorem `RB_1 = U_2 - U_1 = ln(P_1 / P_2)` vs
    Kramers MFPT scaling, Onsager–Machlup forward–backward action asymmetry splitting upper and
    lower semicircular transition paths by `pi omega R^2 / D` (irreversible iff `omega ≠ 0`),
    and convexity/reversibility of the Eq. `(8)` empirical average transition path. -/
def StatementFokkerPlanckLandscapeFluxAndAction : Prop :=
  (∀ (D P F1 F2 dP1 dP2 : ℝ), 0 < P →
    let dU1 := -dP1 / P
    let dU2 := -dP2 / P
    let J := fpFluxVec D P F1 F2 dP1 dP2
    F1 = -D * dU1 + J.1 / P ∧
    F2 = -D * dU2 + J.2 / P ∧
    (J = (0, 0) ↔ F1 = -D * dU1 ∧ F2 = -D * dU2)) ∧
  (∀ (D a omega x1 x2 : ℝ), 0 < D → 0 < a →
    let P := rotDensity a x1 x2
    let F := rotDrift D a omega x1 x2
    let dP1 := -a * x1 * P
    let dP2 := -a * x2 * P
    let J := rotFlux a omega x1 x2
    0 < P ∧
    HasDerivAt (fun u => rotDensity a u x2) dP1 x1 ∧
    HasDerivAt (fun v => rotDensity a x1 v) dP2 x2 ∧
    fpFluxVec D P F.1 F.2 dP1 dP2 = J ∧
    HasDerivAt (fun u => (rotFlux a omega u x2).1) (-a * x1 * J.1) x1 ∧
    HasDerivAt (fun v => (rotFlux a omega x1 v).2) (-a * x2 * J.2) x2 ∧
    (-a * x1 * J.1) + (-a * x2 * J.2) = 0 ∧
    J.1 * (a * x1) + J.2 * (a * x2) = 0 ∧
    rotEntropyProd D a omega x1 x2 = (omega ^ 2 * (x1 ^ 2 + x2 ^ 2) / D) * P ∧
    (omega ≠ 0 → x1 ^ 2 + x2 ^ 2 ≠ 0 → 0 < rotEntropyProd D a omega x1 x2)) ∧
  (∀ Ps P1 P2 tau0 D : ℝ, 0 < Ps → 0 < P1 → 0 < P2 → 0 < tau0 → 0 < D →
    barrierHeight Ps P1 = Real.log (P1 / Ps) ∧
    barrierHeight Ps P2 = Real.log (P2 / Ps) ∧
    relativeBarrierHeight Ps P1 P2 = Real.log (P1 / P2) ∧
    (Ps < P1 → 0 < barrierHeight Ps P1) ∧
    (relativeBarrierHeight Ps P1 P2 = 0 ↔ P1 = P2) ∧
    (0 < relativeBarrierHeight Ps P1 P2 ↔ P2 < P1) ∧
    Real.log (kramersMFPT tau0 D (barrierHeight Ps P1) /
      kramersMFPT tau0 D (barrierHeight Ps P2)) = relativeBarrierHeight Ps P1 P2 / D ∧
    (∀ Delta : ℝ, 0 < Delta →
      kramersMFPT tau0 D (barrierHeight Ps P1 + Delta) =
        kramersMFPT tau0 D (barrierHeight Ps P1) * Real.exp (Delta / D) ∧
      kramersMFPT tau0 D (barrierHeight Ps P1) <
        kramersMFPT tau0 D (barrierHeight Ps P1 + Delta))) ∧
  (∀ D F1 F2 v1 v2 : ℝ, 0 < D →
    omLagrangian D F1 F2 v1 v2 - omLagrangian D F1 F2 (-v1) (-v2) =
      -(v1 * F1 + v2 * F2) / D) ∧
  (∀ D a omega R : ℝ, 0 < D → 0 < a → 0 < R →
    let S_upper := ∫ theta in (0 : ℝ)..Real.pi,
      let x := semiUpper R theta
      let v := semiUpperVel R theta
      let F := rotDrift D a omega x.1 x.2
      omLagrangian D F.1 F.2 v.1 v.2
    let S_lower := ∫ theta in (0 : ℝ)..Real.pi,
      let x := semiLower R theta
      let v := semiLowerVel R theta
      let F := rotDrift D a omega x.1 x.2
      omLagrangian D F.1 F.2 v.1 v.2
    let S_upper_rev := ∫ theta in (0 : ℝ)..Real.pi,
      let x := semiUpper R theta
      let v := semiUpperVel R theta
      let F := rotDrift D a omega x.1 x.2
      omLagrangian D F.1 F.2 (-v.1) (-v.2)
    let S_lower_rev := ∫ theta in (0 : ℝ)..Real.pi,
      let x := semiLower R theta
      let v := semiLowerVel R theta
      let F := rotDrift D a omega x.1 x.2
      omLagrangian D F.1 F.2 (-v.1) (-v.2)
    S_upper = Real.pi * R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) / (4 * D) ∧
    S_lower = Real.pi * R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) / (4 * D) ∧
    S_upper_rev = S_lower ∧
    S_lower_rev = S_upper ∧
    S_upper - S_lower = Real.pi * omega * R ^ 2 / D ∧
    (S_upper = S_lower ↔ omega = 0) ∧
    (0 < omega → S_lower < S_upper ∧ S_upper_rev < S_lower_rev)) ∧
  (∀ (K : ℕ) (phi : Fin K → ℝ → ℝ × ℝ) (c : ℝ × ℝ) (rad t : ℝ),
    0 < K → 0 ≤ rad →
    (∀ k : Fin K, ((phi k t).1 - c.1) ^ 2 + ((phi k t).2 - c.2) ^ 2 ≤ rad ^ 2) →
    ((avgTransitionPath phi t).1 - c.1) ^ 2 + ((avgTransitionPath phi t).2 - c.2) ^ 2 ≤ rad ^ 2) ∧
  (∀ (K : ℕ) (phi : Fin K → ℝ → ℝ × ℝ) (tEnd t : ℝ),
    avgTransitionPath (fun k s => phi k (tEnd - s)) t = avgTransitionPath phi (tEnd - t))

/-- Statement 4: Exact discrete coarse-grained trajectory probability flux properties
    (Section 4.2, Eqs. `(6)`–`(7)`): edge-rate antisymmetry, detailed-balance vanishing,
    exact Trajectory Kirchhoff Conservation Law on `ℤ × ℤ` (zero divergence for every closed
    nearest-neighbor lattice path and `|div| ≤ 1/t_total` globally for arbitrary open paths),
    and explicit zero-divergence nonzero-circulation 4-cell plaquette witness. -/
def StatementDiscreteTrajectoryFluxConservation : Prop :=
  (∀ (N : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (tTotal : ℝ) (α β : ℤ × ℤ),
    netTransitionRate N tTotal β α = -netTransitionRate N tTotal α β ∧
    netTransitionRate N tTotal α α = 0 ∧
    ((∀ u v, N u v = N v u) →
      netTransitionRate N tTotal α β = 0 ∧
      fluxPrintedE6
        (netTransitionRate N tTotal (stepLeft α) α)
        (netTransitionRate N tTotal α (stepRight α))
        (netTransitionRate N tTotal (stepDown α) α)
        (netTransitionRate N tTotal α (stepUp α)) = (0, 0))) ∧
  (∀ (L : ℕ) (γ : ℕ → ℤ × ℤ) (tTotal : ℝ),
    0 < tTotal → IsLatticePath L γ →
    let w := netTransitionRate (trajCount L γ) tTotal
    (∀ α : ℤ × ℤ,
      discreteKirchhoffDiv w α =
        ((if γ 0 = α then (1 : ℝ) else 0) - (if γ L = α then (1 : ℝ) else 0)) / tTotal) ∧
    (∀ α : ℤ × ℤ, |discreteKirchhoffDiv w α| ≤ 1 / tTotal) ∧
    (γ L = γ 0 → ∀ α : ℤ × ℤ, discreteKirchhoffDiv w α = 0)) ∧
  (∀ tTotal : ℝ, 0 < tTotal →
    let w := netTransitionRate (trajCount 4 plaquettePath) tTotal
    IsLatticePath 4 plaquettePath ∧
    plaquettePath 4 = plaquettePath 0 ∧
    (∀ α : ℤ × ℤ, discreteKirchhoffDiv w α = 0) ∧
    w (0, 0) (1, 0) + w (1, 0) (1, 1) + w (1, 1) (0, 1) + w (0, 1) (0, 0) = 4 / tTotal ∧
    fluxPrintedE6 (w (-1, 0) (0, 0)) (w (0, 0) (1, 0)) (w (0, -1) (0, 0)) (w (0, 0) (0, 1)) =
      (1 / (2 * tTotal), -1 / (2 * tTotal)))

/-- Statement 5: Formal verbatim audit of TWO published Methods errata in Section 4.2 of
    Ye & Li (2021) (PMC8581041):
    (i) Inline formula `M7` (`sigma` relative Euclidean distance): squaring outside the sum
    `(∑ P_k)^2` collapses to unnormalized absolute `l_2` distance, strictly underestimates
    true relative `l_2` distance whenever `P` has `≥ 2` active bins, and falsely passes the
    `sigma < 0.06%` steady-state threshold (`0.05%` printed vs `0.50%` exact on `Fin 100`).
    (ii) Eq. `(6)` (`E6`, `M10`, discrete probability flux on rectangular boxes `Delta r_1 × Delta r_2`):
    omitting `1/Delta r_2` and `1/Delta r_1` fails continuum recovery, twists flux direction by
    the box aspect ratio `Delta r_1 / Delta r_2`, and violates physical divergence-freeness on
    Kirchhoff-balanced rectangular cells whenever `Delta r_1 ≠ Delta r_2`. -/
def StatementPublishedMethodsErrataAudit : Prop :=
  (∀ (M : ℕ) (Q P : Fin M → ℝ),
    0 < M → (∀ k, 0 ≤ P k) → (∑ k : Fin M, P k) = 1 →
    sigmaPrintedM7 Q P = Real.sqrt (∑ k : Fin M, (Q k - P k) ^ 2) ∧
    1 / (M : ℝ) ≤ ∑ k : Fin M, P k ^ 2 ∧
    ∑ k : Fin M, P k ^ 2 ≤ 1 ∧
    sigmaExactRelL2 Q P = sigmaPrintedM7 Q P / Real.sqrt (∑ k : Fin M, P k ^ 2) ∧
    sigmaPrintedM7 Q P ≤ sigmaExactRelL2 Q P ∧
    sigmaExactRelL2 Q P ≤ Real.sqrt (M : ℝ) * sigmaPrintedM7 Q P ∧
    (Q ≠ P → (∃ k1 k2 : Fin M, k1 ≠ k2 ∧ 0 < P k1 ∧ 0 < P k2) →
      ∑ k : Fin M, P k ^ 2 < 1 ∧ sigmaPrintedM7 Q P < sigmaExactRelL2 Q P)) ∧
  ((∀ k : Fin 100, 0 < errataWitnessP k) ∧
   (∑ k : Fin 100, errataWitnessP k) = 1 ∧
   (∀ k : Fin 100, 0 < errataWitnessQ k) ∧
   (∑ k : Fin 100, errataWitnessQ k) = 1 ∧
   sigmaPrintedM7 errataWitnessQ errataWitnessP = 1 / 2000 ∧
   sigmaPrintedM7 errataWitnessQ errataWitnessP < 3 / 5000 ∧
   sigmaExactRelL2 errataWitnessQ errataWitnessP = 1 / 200 ∧
   3 / 5000 < sigmaExactRelL2 errataWitnessQ errataWitnessP) ∧
  (∀ dr1 dr2 j1 j2 : ℝ, 0 < dr1 → 0 < dr2 →
    let Jp := fluxPrintedE6 (j1 * dr2) (j1 * dr2) (j2 * dr1) (j2 * dr1)
    fluxExactRect dr1 dr2 (j1 * dr2) (j1 * dr2) (j2 * dr1) (j2 * dr1) = (j1, j2) ∧
    Jp = (j1 * dr2, j2 * dr1) ∧
    Jp.1 * j2 - Jp.2 * j1 = j1 * j2 * (dr2 - dr1)) ∧
  (∀ dr1 dr2 wIn1 wOut1 wIn2 wOut2 : ℝ, 0 < dr1 → 0 < dr2 →
    (wOut1 - wIn1) + (wOut2 - wIn2) = 0 →
    physicalDivExact dr1 dr2 wIn1 wOut1 wIn2 wOut2 = 0 ∧
    physicalDivPrintedE6 dr1 dr2 wIn1 wOut1 wIn2 wOut2 =
      (wOut1 - wIn1) * (1 / dr1 - 1 / dr2) ∧
    (physicalDivPrintedE6 dr1 dr2 wIn1 wOut1 wIn2 wOut2 = 0 ↔ dr1 = dr2 ∨ wOut1 = wIn1)) ∧
  (physicalDivExact 2 1 0 1 0 (-1) = 0 ∧
   physicalDivPrintedE6 2 1 0 1 0 (-1) = -(1 / 2 : ℝ) ∧
   fluxExactRect 2 1 1 1 2 2 = (1, 1) ∧
   fluxPrintedE6 1 1 2 2 = (1, 2))

theorem nonvacuous :
    ∃ f wp : ℝ, 0 < f ∧ f < 1 / 2 ∧ 1 < wp ∧ wp < f⁻¹ ∧
      hebbianWeightMinus f wp = 1517 / 1700 ∧
      wtaEigenval f wp = 183 / 1700 ∧
      nmdaMeanFieldSteady (1 / 2) 2 100 (1 / 20) = 5 / 6 ∧
      physicalDivPrintedE6 2 1 0 1 0 (-1) = -(1 / 2 : ℝ) := by
  refine ⟨3 / 20, 161 / 100, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold hebbianWeightMinus; norm_num
  · unfold wtaEigenval; norm_num
  · unfold nmdaMeanFieldSteady; norm_num
  · unfold physicalDivPrintedE6; norm_num

end BioProblems.DecisionMakingPotentialLandscape
