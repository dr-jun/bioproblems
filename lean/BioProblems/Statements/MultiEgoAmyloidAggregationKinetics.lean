import Mathlib

/-!
# Multi-eGO: An In Silico Lens to Look into Protein Aggregation Kinetics at Atomic Resolution

Formal specification for Emanuele Scalone, Luca Broggini, Cristina Visentin, Davide Erba,
Fran Bačić Toplek, Kaliroi Peqini, Sara Pellegrino, Stefano Ricagno, Cristina Paissoni,
and Carlo Camilloni (2022), *Proceedings of the National Academy of Sciences of the United
States of America* 119(26):e2203181119 (DOI:10.1073/pnas.2203181119, PMID:35737839,
PMC9245614).

Encodes:
1. Multi-eGO hybrid transferable/structure-based Hamiltonian `H(X; X_m, X_a)` (`ueqn1`,
   `me1a`, noting the verbatim Symbol-font typo `K_q` for `K_θ`): exact square-completion,
   unique global minimum, zero-crossing hard-core diameter `σ = 2^{-1/6} r_0`, force,
   harmonic stiffness `72 ε_n / r_0^2`, and inflection/rupture point `(13/7)^{1/6} r_0` of
   the native 12-6 Lennard-Jones contact potential; global Hamiltonian coercivity (bounded
   below by `-∑ ε_n`), dihedral energy envelope `[0, 2K]`, `SE(3)` rigid-body invariance,
   intra- and intermolecular pair symmetry, and the `0.15`-scaled backbone-nitrogen `i → i+4`
   excluded-volume steric contraction factor `0.15^{1/12} ∈ (0.853, 0.855)`.
2. Logarithmic native-contact energy scaling Eq. `[1]` (`me1`):
   `ε_n(P) = ε (1 - ln P / ln P_threshold)`. Proves exact boundary interpolation
   (`ε_n(1) = ε`, `ε_n(P_th) = 0`), exact equivalence to Boltzmann inversion at effective
   thermal scale `T_eff = ε / (-ln P_th)`, strict monotonicity in `P` and anti-monotonicity
   in `P_th`, mandatory cutoff sign-flip obstruction (`ε_n(P) < 0` for `0 < P < P_th`),
   exact first/second derivatives and strict concavity, strict super-linearity over linear
   interpolation on `(P_th, 1)`, and exact half-strength midpoint `ε_n(0.30) = ε/2` at
   Scalone et al.'s `P_threshold = 0.09`.
3. Verbatim audit of **Published Erratum 1** — Display Eq. `ueqn2` (`me1b`):
   printed `S = P(T) log(P(T)/P(E))` (called "the cross-entropy" in text). Proves:
   (a) missing summation/integral over Ramachandran `(φ, ψ)` bins makes the printed pointwise
   score strictly negative whenever `0 < P(T) < P(E)` and sign-indefinite on every pair of
   distinct distributions; (b) summed KL divergence obeys Gibbs' inequality `D_KL ≥ 0` with
   equality iff `P_E = P_T`; (c) cross-entropy `H(P_T, P_E) = H(P_T) + D_KL(P_T ‖ P_E)`
   strictly exceeds KL by the positive target Shannon entropy `H(P_T) > 0`; and (d) for
   Boltzmann reweighting `ueqn3` (`me1c`), proves multi-iteration telescoping, additive
   shift invariance, and exact `2 × 2` cross-ratio conservation under 1D separable dihedral
   potentials `V_D(φ) + V_D(ψ)`, yielding a strict positive KL obstruction whenever target
   and prior Ramachandran maps have different `(φ, ψ)` coupling cross-ratios.
4. Verbatim audit of **Published Erratum 2** — Display Eq. `ueqn4` (`me1d`):
   printed unnormalized Kish `N_eff = (∑ w_i)^2 / (∑ w_i^2)` paired with constraint
   "`N_eff` is greater than `0.6`". Proves `1 ≤ N_eff ≤ N` (strictly `> 1` for `N ≥ 2` and
   all positive Boltzmann weights `w_i > 0`), rendering `N_eff > 0.6` **completely vacuous**
   for every trial parameter choice, even under single-frame collapse; proves that the
   corrected normalized fraction `φ_eff = N_eff / N ∈ [1/N, 1]` rejects single-frame collapse,
   equals `1 / (1 + CV(w)^2)` so `φ_eff > 0.6 ↔ CV(w)^2 < 2/3`, and enforces the Rényi-2 / KL
   trust-region bound `D_KL(p ‖ u) ≤ -ln φ_eff < ln(5/3)`.
5. TTR105–115 amyloid aggregation kinetics & polymorphic cross-β fibril geometry (Results,
   Figs. 2, 4, 5 & Table 1): exact Boltzmann sigmoidal symmetry, maximal rate `r = k/4` at
   inflection `τ_{1/2}`, tangent-intercept lag time `t_lag = τ_{1/2} - 2/k` with universal
   fraction `1/(1 + e^2) ∈ (0.119, 0.120)` and seeded-shift invariance `Δt_lag = Δτ_{1/2}`;
   multistep saturated secondary nucleation scaling (Meisl et al. 2014) proving strict log–log
   convexity `d²(ln τ_{1/2})/d(ln c)² > 0`, slope sandwich `-(n_2 + 1)/2 < γ(c) < -1/2`,
   maximal curvature `n_2²/8` at half-saturation `c = K_M^{1/n_2}`, and lower bound
   `n_2 > 2|γ| - 1`; and helical cross-β crossover law `L_co = (180/|α|) d_β` (`d_β = 4.7 Å`)
   verified against Table 1 TEM/ssNMR parameters plus fixed-monomer length–count trade-off.
-/

namespace BioProblems.MultiEgoAmyloidAggregationKinetics

/-- Native 12-6 Lennard-Jones contact potential in multi-eGO (`ueqn1`, `me1a`):
    `V_nat(ε_n, r_0, r) = ε_n [(r_0 / r)^12 - 2 (r_0 / r)^6]`. -/
noncomputable def ljNativePot (epsN r0 r : ℝ) : ℝ :=
  epsN * ((r0 / r) ^ 12 - 2 * (r0 / r) ^ 6)

/-- Excluded-volume purely repulsive `r^{-12}` potential in multi-eGO (`ueqn1`, `me1a`):
    `V_rep(C_12, r) = C_12 / r^12`. -/
noncomputable def excludedVolPot (c12 r : ℝ) : ℝ :=
  c12 / r ^ 12

/-- Periodic proper/improper dihedral potential in multi-eGO (`ueqn1` and inline `V_D(ϑ)`):
    `V_D(K, n, φ_0, ϑ) = K (1 + cos(n ϑ - φ_0))`. -/
noncomputable def dihedralPot (K : ℝ) (n : ℕ) (phi0 theta : ℝ) : ℝ :=
  K * (1 + Real.cos ((n : ℝ) * theta - phi0))

/-- Full hybrid transferable/structure-based multi-eGO Hamiltonian `H(X; X_m, X_a)` (`ueqn1`, `me1a`)
    evaluated on finite sets of bonds, angles, impropers, proper dihedrals, native pairs,
    and excluded-volume ("other") pairs. Note: verbatim `ueqn1` prints `K_q` for `K_θ`. -/
noncomputable def multiEgoHamiltonian
    {nB nA nI nD nN nO : ℕ}
    (Kr r r0 : Fin nB → ℝ)
    (Kth th th0 : Fin nA → ℝ)
    (Kimp : Fin nI → ℝ) (nImp : Fin nI → ℕ) (phi0Imp phiImp : Fin nI → ℝ)
    (Kdih : Fin nD → ℝ) (nDih : Fin nD → ℕ) (psi0Dih psiDih : Fin nD → ℝ)
    (epsN rNat0 rNat : Fin nN → ℝ)
    (c12 rOth : Fin nO → ℝ) : ℝ :=
  (∑ i : Fin nB, Kr i * (r i - r0 i) ^ 2) +
  (∑ i : Fin nA, Kth i * (th i - th0 i) ^ 2) +
  (∑ i : Fin nI, dihedralPot (Kimp i) (nImp i) (phi0Imp i) (phiImp i)) +
  (∑ i : Fin nD, dihedralPot (Kdih i) (nDih i) (psi0Dih i) (psiDih i)) +
  (∑ i : Fin nN, ljNativePot (epsN i) (rNat0 i) (rNat i)) +
  (∑ i : Fin nO, excludedVolPot (c12 i) (rOth i))

/-- Euclidean inter-atomic distance `r_ij = ‖x_i - x_j‖_2` in `ℝ^3`. -/
noncomputable def atomPairDist (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x - y‖

/-- Logarithmic native contact energy scaling verbatim from Eq. `[1]` (`me1`):
    `ε_n(P) = ε (1 - ln P / ln P_threshold)`. -/
noncomputable def nativeContactEnergyEq1 (eps Pth P : ℝ) : ℝ :=
  eps * (1 - Real.log P / Real.log Pth)

/-- Effective Boltzmann-inversion thermal energy scale `T_eff = ε / (-ln P_threshold)`
    induced by Eq. `[1]`. -/
noncomputable def effectiveContactTemp (eps Pth : ℝ) : ℝ :=
  eps / (-Real.log Pth)

/-- Linear interpolation benchmark between `(P_th, 0)` and `(1, ε)`. -/
noncomputable def linearContactEnergy (eps Pth P : ℝ) : ℝ :=
  eps * ((P - Pth) / (1 - Pth))

/-- Verbatim printed Eq. `ueqn2` (`me1b`), omitting summation/integration over Ramachandran bins:
    pointwise `s(p_T, p_E) = p_T ln(p_T / p_E)`. -/
noncomputable def ramachandranPrintedEq2 (pT pE : ℝ) : ℝ :=
  pT * Real.log (pT / pE)

/-- Corrected summed Kullback–Leibler divergence (relative entropy) over `m` Ramachandran bins:
    `D_KL(P_T ‖ P_E) = ∑_k P_T(k) ln(P_T(k) / P_E(k))`. -/
noncomputable def klDivergence {m : ℕ} (pT pE : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, pT k * Real.log (pT k / pE k)

/-- True cross-entropy `H(P_T, P_E) = -∑_k P_T(k) ln P_E(k)`. -/
noncomputable def crossEntropy {m : ℕ} (pT pE : Fin m → ℝ) : ℝ :=
  -(∑ k : Fin m, pT k * Real.log (pE k))

/-- Shannon entropy of the target Ramachandran distribution `H(P_T) = -∑_k P_T(k) ln P_T(k)`. -/
noncomputable def shannonEntropy {m : ℕ} (pT : Fin m → ℝ) : ℝ :=
  -(∑ k : Fin m, pT k * Real.log (pT k))

/-- Verbatim Boltzmann reweighting factor Eq. `ueqn3` (`me1c`) from iteration `i - 1` to `i`:
    `w(φ, ψ) = exp(-((V_φ^i(φ) + V_ψ^i(ψ)) - (V_φ^{i-1}(φ) + V_ψ^{i-1}(ψ))) / (k_B T))`. -/
noncomputable def boltzmannReweightEq3 (kBT VphiPrev VpsiPrev VphiCurr VpsiCurr : ℝ) : ℝ :=
  Real.exp (-((VphiCurr + VpsiCurr) - (VphiPrev + VpsiPrev)) / kBT)

/-- Normalized 2D Ramachandran distribution after separable 1D dihedral reweighting (`ueqn3`). -/
noncomputable def reweightedRamachandran2D {m1 m2 : ℕ}
    (kBT : ℝ) (p0 : Fin m1 → Fin m2 → ℝ)
    (dVphi : Fin m1 → ℝ) (dVpsi : Fin m2 → ℝ) (a : Fin m1) (b : Fin m2) : ℝ :=
  (p0 a b * Real.exp (-(dVphi a + dVpsi b) / kBT)) /
    (∑ i : Fin m1, ∑ j : Fin m2, p0 i j * Real.exp (-(dVphi i + dVpsi j) / kBT))

/-- 2D KL divergence on a product `(φ, ψ)` Ramachandran grid `Fin m1 × Fin m2`. -/
noncomputable def klDivergence2D {m1 m2 : ℕ} (pT pE : Fin m1 → Fin m2 → ℝ) : ℝ :=
  ∑ i : Fin m1, ∑ j : Fin m2, pT i j * Real.log (pT i j / pE i j)

/-- Local `2 × 2` odds-ratio (cross-ratio) measuring `(φ, ψ)` statistical coupling on a
    Ramachandran distribution. -/
noncomputable def ramachandranCrossRatio {m1 m2 : ℕ} (p : Fin m1 → Fin m2 → ℝ)
    (a1 a2 : Fin m1) (b1 b2 : Fin m2) : ℝ :=
  (p a1 b1 * p a2 b2) / (p a1 b2 * p a2 b1)

/-- Verbatim printed Kish effective sample size Eq. `ueqn4` (`me1d`), omitting `1/N`:
    `N_eff = (∑ w_i)^2 / (∑ w_i^2)`. -/
noncomputable def kishNeffPrintedEq4 {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i) ^ 2 / (∑ i : Fin N, w i ^ 2)

/-- Corrected normalized Kish effective sample fraction `φ_eff = N_eff / N ∈ [1/N, 1]`. -/
noncomputable def kishEffectiveFraction {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i) ^ 2 / ((N : ℝ) * ∑ i : Fin N, w i ^ 2)

/-- Empirical mean of weights `w̄ = (1/N) ∑ w_i`. -/
noncomputable def weightMean {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i) / (N : ℝ)

/-- Empirical variance of weights `Var(w) = (1/N) ∑ (w_i - w̄)^2`. -/
noncomputable def weightVar {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (w i - weightMean w) ^ 2) / (N : ℝ)

/-- Squared coefficient of variation `CV^2(w) = Var(w) / w̄^2`. -/
noncomputable def weightCVSq {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  weightVar w / (weightMean w) ^ 2

/-- Normalized empirical reweighted probabilities `p_i = w_i / ∑ w_j`. -/
noncomputable def normalizedWeights {N : ℕ} (w : Fin N → ℝ) : Fin N → ℝ :=
  fun i => w i / (∑ j : Fin N, w j)

/-- Uniform prior distribution `u_i = 1 / N` over `N` MD frames. -/
noncomputable def uniformDist (N : ℕ) : Fin N → ℝ :=
  fun _ => 1 / (N : ℝ)

/-- Normalized Boltzmann sigmoidal fibril mass fraction `m(t) = 1 / (1 + exp(-k (t - τ_{1/2})))`
    used in Results (Fig. 4A, Fig. 5A). -/
noncomputable def boltzmannSigmoid (k tauHalf t : ℝ) : ℝ :=
  1 / (1 + Real.exp (-k * (t - tauHalf)))

/-- Tangent-intercept lag time `t_lag` defined as the time-axis intercept of the tangent line
    to the normalized sigmoidal curve at `τ_{1/2}` with slope `r = m'(τ_{1/2}) = k / 4`. -/
noncomputable def sigmoidalLagTime (k tauHalf : ℝ) : ℝ :=
  tauHalf - 2 / k

/-- Multistep saturated secondary nucleation half-time scaling law (Meisl et al. 2014, ref. 56;
    Results Fig. 2B) in log-concentration `u = ln c`:
    `ln τ_{1/2}(e^u) = ln A - ((n_2 + 1)/2) u + (1/2) ln(1 + exp(n_2 u) / K_M)`. -/
noncomputable def logHalfTimeSaturatedSecNuc (A KM n2 u : ℝ) : ℝ :=
  Real.log A - ((n2 + 1) / 2) * u + (1 / 2 : ℝ) * Real.log (1 + Real.exp (n2 * u) / KM)

/-- Local double-log scaling exponent `γ(u) = d(ln τ_{1/2})/d(ln c)` for multistep saturated
    secondary nucleation. -/
noncomputable def scalingExponentSaturatedSecNuc (KM n2 u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) - n2 / (2 * (1 + Real.exp (n2 * u) / KM))

/-- Cross-β amyloid fibril helical crossover distance (`180°` half-pitch)
    `L_co = (180 / |α|) d_β` from per-monomer twist `α` (degrees) and strand spacing `d_β`. -/
noncomputable def fibrilCrossoverDist (alphaDeg dBeta : ℝ) : ℝ :=
  (180 / |alphaDeg|) * dBeta

/-- Statement 1: Multi-eGO hybrid Hamiltonian (`ueqn1`, `me1a`), native 12-6 Lennard-Jones
    mechanics (global minimum, hard-core zero crossing, force, harmonic stiffness `72 ε_n / r_0^2`,
    inflection/rupture radius `(13/7)^{1/6} r_0`), global coercivity bound `H ≥ -∑ ε_n`,
    `SE(3)` and intra- and intermolecular symmetry, and `0.15`-scaled backbone-N excluded-volume
    steric contraction `0.15^{1/12} ∈ (0.853, 0.855)`. -/
def StatementMultiEgoHamiltonianCoercivityAndLJMechanics : Prop :=
  (∀ epsN r0 r : ℝ, 0 < r0 → 0 < r →
    ljNativePot epsN r0 r = epsN * (((r0 / r) ^ 6 - 1) ^ 2 - 1) ∧
    (0 ≤ epsN → -epsN ≤ ljNativePot epsN r0 r) ∧
    (0 < epsN → (ljNativePot epsN r0 r = -epsN ↔ r = r0)) ∧
    (0 < epsN → (ljNativePot epsN r0 r = 0 ↔ r = r0 / (2 : ℝ) ^ ((1 : ℝ) / 6))) ∧
    (0 < epsN → r0 / (2 : ℝ) ^ ((1 : ℝ) / 6) < r → ljNativePot epsN r0 r < 0) ∧
    (0 < epsN → r < r0 / (2 : ℝ) ^ ((1 : ℝ) / 6) → 0 < ljNativePot epsN r0 r)) ∧
  (∀ epsN r0 r : ℝ, 0 < r0 → 0 < r →
    HasDerivAt (fun x => ljNativePot epsN r0 x)
      ((12 * epsN * r0 ^ 6 / r ^ 7) * (1 - (r0 / r) ^ 6)) r ∧
    HasDerivAt (fun x => (12 * epsN * r0 ^ 6 / x ^ 7) * (1 - (r0 / x) ^ 6))
      ((12 * epsN * r0 ^ 6 / r ^ 8) * (13 * (r0 / r) ^ 6 - 7)) r) ∧
  (∀ epsN r0 : ℝ, 0 < epsN → 0 < r0 →
    let rInfl := r0 * ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6)
    (12 * epsN * r0 ^ 6 / r0 ^ 8) * (13 * (r0 / r0) ^ 6 - 7) = 72 * epsN / r0 ^ 2 ∧
    r0 < rInfl ∧
    (12 * epsN * r0 ^ 6 / rInfl ^ 8) * (13 * (r0 / rInfl) ^ 6 - 7) = 0 ∧
    ljNativePot epsN r0 rInfl = -(133 / 169 : ℝ) * epsN) ∧
  (∀ (nB nA nI nD nN nO : ℕ)
      (Kr r r0 : Fin nB → ℝ) (Kth th th0 : Fin nA → ℝ)
      (Kimp : Fin nI → ℝ) (nImp : Fin nI → ℕ) (phi0Imp phiImp : Fin nI → ℝ)
      (Kdih : Fin nD → ℝ) (nDih : Fin nD → ℕ) (psi0Dih psiDih : Fin nD → ℝ)
      (epsN rNat0 rNat : Fin nN → ℝ) (c12 rOth : Fin nO → ℝ),
    (∀ i, 0 ≤ Kr i) → (∀ i, 0 ≤ Kth i) →
    (∀ i, 0 ≤ Kimp i) → (∀ i, 0 ≤ Kdih i) →
    (∀ i, 0 ≤ epsN i ∧ 0 < rNat0 i ∧ 0 < rNat i) →
    (∀ i, 0 ≤ c12 i ∧ 0 < rOth i) →
    -(∑ i : Fin nN, epsN i) ≤
      multiEgoHamiltonian Kr r r0 Kth th th0 Kimp nImp phi0Imp phiImp
        Kdih nDih psi0Dih psiDih epsN rNat0 rNat c12 rOth ∧
    ((∃ j : Fin nO, 0 < c12 j) →
      -(∑ i : Fin nN, epsN i) <
        multiEgoHamiltonian Kr r r0 Kth th th0 Kimp nImp phi0Imp phiImp
          Kdih nDih psi0Dih psiDih epsN rNat0 rNat c12 rOth)) ∧
  (∀ (K : ℝ) (n : ℕ) (phi0 theta : ℝ), 0 ≤ K →
    0 ≤ dihedralPot K n phi0 theta ∧ dihedralPot K n phi0 theta ≤ 2 * K) ∧
  (∀ (x y : EuclideanSpace ℝ (Fin 3))
      (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (t : EuclideanSpace ℝ (Fin 3)) (epsN r0 c12 : ℝ),
    atomPairDist (R x + t) (R y + t) = atomPairDist x y ∧
    atomPairDist x y = atomPairDist y x ∧
    ljNativePot epsN r0 (atomPairDist (R x + t) (R y + t)) =
      ljNativePot epsN r0 (atomPairDist x y) ∧
    excludedVolPot c12 (atomPairDist (R x + t) (R y + t)) =
      excludedVolPot c12 (atomPairDist x y)) ∧
  (∀ alpha c12 r : ℝ, 0 < alpha → 0 < r →
    excludedVolPot (alpha * c12) (alpha ^ ((1 : ℝ) / 12) * r) = excludedVolPot c12 r) ∧
  ((0.853 : ℝ) < ((15 : ℝ) / 100) ^ ((1 : ℝ) / 12) ∧
   ((15 : ℝ) / 100) ^ ((1 : ℝ) / 12) < (0.855 : ℝ))

/-- Statement 2: Logarithmic native contact energy scaling Eq. `[1]` (`me1`): exact boundary
    interpolation, Boltzmann-inversion equivalence, inverse exponential law, cutoff sign-flip
    obstruction, strict monotonicity & concavity, strict domination over linear interpolation,
    and exact half-strength midpoint `P = 0.30` at Scalone et al.'s `P_threshold = 0.09`. -/
def StatementLogarithmicNativeContactScalingEq1 : Prop :=
  (∀ eps Pth P : ℝ, 0 < eps → 0 < Pth → Pth < 1 → 0 < P →
    nativeContactEnergyEq1 eps Pth 1 = eps ∧
    nativeContactEnergyEq1 eps Pth Pth = 0 ∧
    0 < effectiveContactTemp eps Pth ∧
    nativeContactEnergyEq1 eps Pth P =
      effectiveContactTemp eps Pth * Real.log (P / Pth) ∧
    Pth * Real.exp (nativeContactEnergyEq1 eps Pth P / effectiveContactTemp eps Pth) = P) ∧
  (∀ eps Pth P : ℝ, 0 < eps → 0 < Pth → Pth < 1 → 0 < P →
    (Pth < P ∧ P < 1 → 0 < nativeContactEnergyEq1 eps Pth P ∧
      nativeContactEnergyEq1 eps Pth P < eps) ∧
    (P < Pth → nativeContactEnergyEq1 eps Pth P < 0)) ∧
  (∀ eps Pth P1 P2 : ℝ, 0 < eps → 0 < Pth → Pth < 1 → 0 < P1 → P1 < P2 →
    nativeContactEnergyEq1 eps Pth P1 < nativeContactEnergyEq1 eps Pth P2 ∧
    nativeContactEnergyEq1 eps Pth P2 - nativeContactEnergyEq1 eps Pth P1 =
      effectiveContactTemp eps Pth * Real.log (P2 / P1)) ∧
  (∀ eps Pth1 Pth2 P : ℝ, 0 < eps → 0 < Pth1 → Pth1 < Pth2 → Pth2 < P → P < 1 →
    nativeContactEnergyEq1 eps Pth2 P < nativeContactEnergyEq1 eps Pth1 P) ∧
  (∀ eps Pth P : ℝ, 0 < eps → 0 < Pth → Pth < 1 → 0 < P →
    HasDerivAt (fun x => nativeContactEnergyEq1 eps Pth x)
      (eps / (P * (-Real.log Pth))) P ∧
    HasDerivAt (fun x => eps / (x * (-Real.log Pth)))
      (-(eps / (P ^ 2 * (-Real.log Pth)))) P ∧
    0 < eps / (P * (-Real.log Pth)) ∧
    -(eps / (P ^ 2 * (-Real.log Pth))) < 0) ∧
  (∀ eps Pth P : ℝ, 0 < eps → 0 < Pth → Pth < 1 → Pth < P → P < 1 →
    linearContactEnergy eps Pth P < nativeContactEnergyEq1 eps Pth P) ∧
  (∀ eps Pth alpha : ℝ, 0 < Pth → Pth < 1 →
    nativeContactEnergyEq1 eps Pth (Pth ^ (1 - alpha)) = alpha * eps) ∧
  (∀ eps : ℝ, 0 < eps →
    nativeContactEnergyEq1 eps (9 / 100) (3 / 10) = eps / 2 ∧
    linearContactEnergy eps (9 / 100) (3 / 10) = (3 / 13 : ℝ) * eps ∧
    linearContactEnergy eps (9 / 100) (3 / 10) < nativeContactEnergyEq1 eps (9 / 100) (3 / 10))

/-- Statement 3: Verbatim audit of **Published Erratum 1** (`ueqn2`, `me1b`) and Boltzmann
    reweighting (`ueqn3`, `me1c`). Proves pointwise sign-indefiniteness of unsummed `ueqn2`
    on every pair of distinct distributions, Gibbs' inequality `D_KL ≥ 0` with unique equality
    for summed relative entropy, exact cross-entropy separation `H(P_T, P_E) = H(P_T) + D_KL`
    with `H(P_T) > 0`, multi-step telescoping & gauge invariance of `ueqn3`, and exact `2 × 2`
    cross-ratio conservation proving a strict positive KL obstruction for 1D separable
    dihedral potentials whenever target and prior `(φ, ψ)` couplings differ. -/
def StatementPublishedErratumRamachandranEntropyEq2 : Prop :=
  (∀ pT pE : ℝ, 0 < pT → pT < pE → ramachandranPrintedEq2 pT pE < 0) ∧
  (∀ (m : ℕ) (pT pE : Fin m → ℝ),
    (∀ k, 0 < pT k) → (∀ k, 0 < pE k) →
    (∑ k, pT k) = 1 → (∑ k, pE k) = 1 → pT ≠ pE →
    (∃ kNeg : Fin m, ramachandranPrintedEq2 (pT kNeg) (pE kNeg) < 0) ∧
    (∃ kPos : Fin m, 0 < ramachandranPrintedEq2 (pT kPos) (pE kPos))) ∧
  (∀ (m : ℕ) (pT pE : Fin m → ℝ),
    (∀ k, 0 < pT k) → (∀ k, 0 < pE k) →
    (∑ k, pT k) = 1 → (∑ k, pE k) = 1 →
    0 ≤ klDivergence pT pE ∧
    (klDivergence pT pE = 0 ↔ pT = pE) ∧
    crossEntropy pT pE = shannonEntropy pT + klDivergence pT pE ∧
    shannonEntropy pT ≤ crossEntropy pT pE ∧
    ((∀ k, pT k < 1) → 0 < shannonEntropy pT ∧
      klDivergence pT pE < crossEntropy pT pE)) ∧
  (ramachandranPrintedEq2 (1 / 4) (3 / 4) < 0 ∧
   klDivergence (![(1 / 4 : ℝ), 3 / 4]) (![(3 / 4 : ℝ), 1 / 4]) = (1 / 2 : ℝ) * Real.log 3 ∧
   0 < klDivergence (![(1 / 4 : ℝ), 3 / 4]) (![(3 / 4 : ℝ), 1 / 4])) ∧
  (∀ (M : ℕ) (kBT : ℝ) (Vphi Vpsi : Fin (M + 1) → ℝ), 0 < kBT →
    (∏ r : Fin M,
      boltzmannReweightEq3 kBT (Vphi r.castSucc) (Vpsi r.castSucc)
        (Vphi r.succ) (Vpsi r.succ)) =
      boltzmannReweightEq3 kBT (Vphi 0) (Vpsi 0) (Vphi (Fin.last M)) (Vpsi (Fin.last M))) ∧
  (∀ (m1 m2 : ℕ) (kBT c1 c2 : ℝ) (p0 : Fin m1 → Fin m2 → ℝ)
      (dVphi : Fin m1 → ℝ) (dVpsi : Fin m2 → ℝ)
      (a1 a2 : Fin m1) (b1 b2 : Fin m2),
    0 < kBT → (∀ i j, 0 < p0 i j) →
    reweightedRamachandran2D kBT p0 (fun i => dVphi i + c1) (fun j => dVpsi j + c2) a1 b1 =
      reweightedRamachandran2D kBT p0 dVphi dVpsi a1 b1 ∧
    ramachandranCrossRatio (reweightedRamachandran2D kBT p0 dVphi dVpsi) a1 a2 b1 b2 =
      ramachandranCrossRatio p0 a1 a2 b1 b2) ∧
  (∀ (m1 m2 : ℕ) (kBT : ℝ) (pT p0 : Fin m1 → Fin m2 → ℝ)
      (dVphi : Fin m1 → ℝ) (dVpsi : Fin m2 → ℝ),
    0 < kBT → (∀ i j, 0 < pT i j) → (∀ i j, 0 < p0 i j) →
    (∑ i : Fin m1, ∑ j : Fin m2, pT i j) = 1 →
    (∃ a1 a2 b1 b2, ramachandranCrossRatio pT a1 a2 b1 b2 ≠
      ramachandranCrossRatio p0 a1 a2 b1 b2) →
    0 < klDivergence2D pT (reweightedRamachandran2D kBT p0 dVphi dVpsi))

/-- Statement 4: Verbatim audit of **Published Erratum 2** (`ueqn4`, `me1d`). Proves universal
    bounds `1 ≤ N_eff ≤ N` (strictly `> 1` for `N ≥ 2`), rendering the printed constraint
    `N_eff > 0.6` **completely vacuous** for all Boltzmann reweighting potentials; proves that
    the corrected normalized fraction `φ_eff = N_eff / N ∈ [1/N, 1]` rejects single-frame
    collapse, obeys scale/shift invariance, satisfies the exact coefficient-of-variation law
    `φ_eff = 1 / (1 + CV^2(w))` (hence `φ_eff > 0.6 ↔ CV^2(w) < 2/3`), and enforces the
    Rényi-2 / KL trust-region bound `D_KL(p ‖ u) ≤ -ln φ_eff < ln(5/3)`. -/
def StatementPublishedErratumKishEffectiveSampleSizeEq4 : Prop :=
  (∀ (N : ℕ) (w : Fin N → ℝ), 0 < N → (∀ i, 0 < w i) →
    1 ≤ kishNeffPrintedEq4 w ∧
    kishNeffPrintedEq4 w ≤ (N : ℝ) ∧
    (2 ≤ N → 1 < kishNeffPrintedEq4 w) ∧
    (6 / 10 : ℝ) < kishNeffPrintedEq4 w ∧
    (kishNeffPrintedEq4 w = (N : ℝ) ↔ ∀ i j : Fin N, w i = w j)) ∧
  (∀ (N : ℕ) (kBT : ℝ) (dV : Fin N → ℝ), 0 < N → 0 < kBT →
    (6 / 10 : ℝ) < kishNeffPrintedEq4 (fun i => Real.exp (-dV i / kBT))) ∧
  (∀ (N : ℕ) (w : Fin N → ℝ) (c : ℝ), 0 < N → (∀ i, 0 < w i) → 0 < c →
    1 / (N : ℝ) ≤ kishEffectiveFraction w ∧
    kishEffectiveFraction w ≤ 1 ∧
    (2 ≤ N → 1 / (N : ℝ) < kishEffectiveFraction w) ∧
    (kishEffectiveFraction w = 1 ↔ ∀ i j : Fin N, w i = w j) ∧
    kishNeffPrintedEq4 (fun i => c * w i) = kishNeffPrintedEq4 w ∧
    kishEffectiveFraction (fun i => c * w i) = kishEffectiveFraction w) ∧
  (∀ (N : ℕ) (delta : ℝ), 2 ≤ N → 0 < delta → delta < 1 / (20 * (N : ℝ)) →
    let w : Fin N → ℝ := fun i => if i.val = 0 then 1 else delta
    (6 / 10 : ℝ) < kishNeffPrintedEq4 w ∧ kishEffectiveFraction w < (6 / 10 : ℝ)) ∧
  (∀ (N : ℕ) (w : Fin N → ℝ), 0 < N → (∀ i, 0 < w i) →
    kishEffectiveFraction w = 1 / (1 + weightCVSq w) ∧
    ((6 / 10 : ℝ) < kishEffectiveFraction w ↔ weightCVSq w < (2 / 3 : ℝ))) ∧
  (∀ (N : ℕ) (w : Fin N → ℝ), 0 < N → (∀ i, 0 < w i) →
    0 ≤ klDivergence (normalizedWeights w) (uniformDist N) ∧
    klDivergence (normalizedWeights w) (uniformDist N) ≤ -Real.log (kishEffectiveFraction w) ∧
    ((6 / 10 : ℝ) < kishEffectiveFraction w →
      klDivergence (normalizedWeights w) (uniformDist N) < Real.log (5 / 3)))

/-- Statement 5: TTR105–115 amyloid aggregation kinetics & polymorphic cross-β fibril geometry
    (Results, Figs. 2, 4, 5 & Table 1): exact Boltzmann sigmoidal symmetry, inflection rate
    `r = k/4`, tangent lag time `t_lag = τ_{1/2} - 2/k` with universal fraction `1/(1 + e^2)`
    and seeded shift invariance; multistep saturated secondary nucleation log–log convexity
    `d²(ln τ_{1/2})/d(ln c)² > 0`, slope sandwich `-(n_2 + 1)/2 < γ < -1/2`, maximal curvature
    `n_2²/8` at half-saturation, and `n_2 > 2|γ| - 1`; and helical cross-β crossover law
    `L_co = (180/|α|) d_β` (`d_β = 4.7 Å`) matching Table 1 TEM/ssNMR plus fixed-monomer
    length–count inverse trade-off. -/
def StatementAmyloidAggregationKineticsAndFibrilGeometry : Prop :=
  (∀ k tauHalf t delta : ℝ, 0 < k →
    boltzmannSigmoid k tauHalf tauHalf = 1 / 2 ∧
    1 - boltzmannSigmoid k tauHalf (tauHalf + delta) =
      boltzmannSigmoid k tauHalf (tauHalf - delta) ∧
    HasDerivAt (fun x => boltzmannSigmoid k tauHalf x)
      (k * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t)) t ∧
    HasDerivAt (fun x => k * boltzmannSigmoid k tauHalf x * (1 - boltzmannSigmoid k tauHalf x))
      (k ^ 2 * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) *
        (1 - 2 * boltzmannSigmoid k tauHalf t)) t ∧
    k * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) ≤ k / 4 ∧
    (t ≠ tauHalf →
      k * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) < k / 4) ∧
    (t < tauHalf →
      0 < k ^ 2 * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) *
        (1 - 2 * boltzmannSigmoid k tauHalf t)) ∧
    (tauHalf < t →
      k ^ 2 * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) *
        (1 - 2 * boltzmannSigmoid k tauHalf t) < 0)) ∧
  (∀ k tauHalf tauSeed : ℝ, 0 < k →
    (1 / 2 : ℝ) + (k / 4) * (sigmoidalLagTime k tauHalf - tauHalf) = 0 ∧
    boltzmannSigmoid k tauHalf (sigmoidalLagTime k tauHalf) = 1 / (1 + Real.exp 2) ∧
    (0.119 : ℝ) < boltzmannSigmoid k tauHalf (sigmoidalLagTime k tauHalf) ∧
    boltzmannSigmoid k tauHalf (sigmoidalLagTime k tauHalf) < (0.120 : ℝ) ∧
    tauHalf - tauSeed = sigmoidalLagTime k tauHalf - sigmoidalLagTime k tauSeed) ∧
  (∀ A KM n2 u : ℝ, 0 < A → 0 < KM → 0 < n2 →
    HasDerivAt (fun x => logHalfTimeSaturatedSecNuc A KM n2 x)
      (scalingExponentSaturatedSecNuc KM n2 u) u ∧
    HasDerivAt (fun x => scalingExponentSaturatedSecNuc KM n2 x)
      ((n2 ^ 2 / 2) * (Real.exp (n2 * u) / KM) / (1 + Real.exp (n2 * u) / KM) ^ 2) u ∧
    0 < (n2 ^ 2 / 2) * (Real.exp (n2 * u) / KM) / (1 + Real.exp (n2 * u) / KM) ^ 2 ∧
    (n2 ^ 2 / 2) * (Real.exp (n2 * u) / KM) / (1 + Real.exp (n2 * u) / KM) ^ 2 ≤ n2 ^ 2 / 8 ∧
    -((n2 + 1) / 2) < scalingExponentSaturatedSecNuc KM n2 u ∧
    scalingExponentSaturatedSecNuc KM n2 u < -(1 / 2 : ℝ) ∧
    scalingExponentSaturatedSecNuc KM n2 (Real.log KM / n2) = -((n2 + 2) / 4)) ∧
  (∀ KM n2 u gamma0 : ℝ, 0 < KM → 0 < n2 →
    scalingExponentSaturatedSecNuc KM n2 u ≤ -gamma0 → 2 * gamma0 - 1 < n2) ∧
  (∀ a1 a2 dBeta : ℝ, 0 < dBeta → 0 < |a1| → |a1| < |a2| →
    fibrilCrossoverDist a2 dBeta < fibrilCrossoverDist a1 dBeta) ∧
  (1041 - 24 < fibrilCrossoverDist (-0.81) 4.7 ∧
   fibrilCrossoverDist (-0.81) 4.7 < 1041 + 24 ∧
   1185 - 43 < fibrilCrossoverDist (-0.71) 4.7 ∧
   fibrilCrossoverDist (-0.71) 4.7 < 1185 + 43 ∧
   995 < fibrilCrossoverDist (-0.85) 4.7 ∧
   fibrilCrossoverDist (-0.85) 4.7 < 996) ∧
  (∀ Ntot dBeta Scross Nfib1 Nfib2 : ℝ,
    0 < Ntot → 0 < dBeta → 0 < Scross → 0 < Nfib1 → Nfib1 < Nfib2 →
    Ntot * dBeta / (Nfib2 * Scross) < Ntot * dBeta / (Nfib1 * Scross))

theorem nonvacuous :
    ljNativePot 1 4.7 4.7 = -1 ∧
    nativeContactEnergyEq1 1 (9 / 100) (3 / 10) = 1 / 2 ∧
    kishNeffPrintedEq4 (![(1 : ℝ), 1 / 100]) > 6 / 10 ∧
    kishEffectiveFraction (![(1 : ℝ), 1 / 100]) < 6 / 10 ∧
    boltzmannSigmoid 2 10 10 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ljNativePot
    norm_num
  · unfold nativeContactEnergyEq1
    have hlog : Real.log ((9 : ℝ) / 100) = 2 * Real.log ((3 : ℝ) / 10) := by
      have hsq : ((9 : ℝ) / 100) = ((3 : ℝ) / 10) ^ 2 := by norm_num
      rw [hsq, Real.log_pow]
      norm_num
    rw [hlog]
    have hne : Real.log ((3 : ℝ) / 10) ≠ 0 := by
      exact ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
    field_simp [hne]
    ring
  · unfold kishNeffPrintedEq4
    norm_num [Fin.sum_univ_two]
  · unfold kishEffectiveFraction
    norm_num [Fin.sum_univ_two]
  · unfold boltzmannSigmoid
    norm_num

end BioProblems.MultiEgoAmyloidAggregationKinetics
