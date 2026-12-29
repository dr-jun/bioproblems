import Mathlib

/-!
# Dynamics of Random Recurrent Neural Networks: Colored Noise and Sublinear Activations

Formal specification for Mato, Rigatuso, and Torroba (2026),
arXiv:2610.31575 (q-bio.NC, cond-mat.dis-nn).
Encodes the Ornstein-Uhlenbeck colored noise parameters and Pade-type odd sublinear
activation (L277-L296), the weak-disorder perturbative splitting between linear
instability lambda_{c,1} and chaos threshold lambda_{c,2} with exact f^(5)(0)
cancellation (L655, L711-L737), the Poschl-Teller soliton and bound/zero eigenstates
(L840-L872), the spectral participation dimension D_PR(omega)/N and its universal
zero-frequency minimum D_0^2 scaling (L1088-L1110), and the Schrodinger-Lyapunov
equivalence with Hann window normalization (L530-L538, L1052-L1053).
-/

namespace BioProblems.ColoredNoiseSublinearRNNDynamics

/-- Pade-type smooth odd sublinear activation function (L290). -/
noncomputable def padeAct (beta p phi : ℝ) : ℝ :=
  phi * (1 + beta ^ 2 * phi ^ 2) ^ (-(1 - p) / 2)

/-- Small-q expansion polynomial for V(q, q) - V(0, q) up to O(q^4) (L655). -/
noncomputable def vDiffPoly (lam2 q f3 f5 : ℝ) : ℝ :=
  -(1 / 2) * (1 - lam2) * q ^ 2 + (lam2 / 2) * f3 * q ^ 3 +
    lam2 * ((1 / 6) * f3 ^ 2 + (1 / 8) * f5) * q ^ 4

/-- Weak-disorder linear instability expansion lambda_{c,1}^2(q) (L711). -/
noncomputable def lam2C1Poly (q f3 f5 : ℝ) : ℝ :=
  1 - f3 * q + (1 / 4) * (f3 ^ 2 - f5) * q ^ 2

/-- Weak-disorder chaos threshold expansion lambda_{c,2}^2(q) from L730. -/
noncomputable def lam2C2Poly (q f3 f5 : ℝ) : ℝ :=
  1 - f3 * q + ((7 / 12) * f3 ^ 2 - (1 / 4) * f5) * q ^ 2

/-- Noiseless quartic-potential soliton C_phi^(0)(t) (L850). -/
noncomputable def solitonC (kappa lam3 t : ℝ) : ℝ :=
  Real.sqrt (2 * kappa ^ 2 / lam3) / Real.cosh (kappa * t)

/-- Poschl-Teller ground bound eigenstate psi_b(t) = sech^2(kappa t) (L861). -/
noncomputable def poschlTellerGround (kappa t : ℝ) : ℝ :=
  (Real.cosh (kappa * t))⁻¹ ^ 2

/-- Poschl-Teller potential W(t) = tau^2 kappa^2 (1 - 6 sech^2(kappa t)) (L857). -/
noncomputable def poschlTellerPot (tau kappa t : ℝ) : ℝ :=
  tau ^ 2 * kappa ^ 2 * (1 - 6 / (Real.cosh (kappa * t)) ^ 2)

/-- Frequency-dependent participation dimension ratio D_PR(omega)/N (L1092). -/
noncomputable def dprOverN (tau lamEff omega : ℝ) : ℝ :=
  (1 - lamEff ^ 2 / (1 + tau ^ 2 * omega ^ 2)) ^ 2

/-- Off-diagonal four-point spectral kernel bracket in Eq. (eq:Gammafinalmodel) (L1088). -/
noncomputable def gammaBracket (tau lamEff omega : ℝ) : ℝ :=
  (1 + tau ^ 2 * omega ^ 2) ^ 2 / (1 + tau ^ 2 * omega ^ 2 - lamEff ^ 2) ^ 2 - 1

/-- Schrodinger ground-state energy E = 1 - (1 + Lambda_L * tau)^2 (L530). -/
def schrodingerEnergy (tau lamL : ℝ) : ℝ :=
  1 - (1 + lamL * tau) ^ 2

/-- Hann window weights w_k = (1/2) * (1 - cos(2 pi k / (L - 1))) (L1052). -/
noncomputable def hannWeight (L k : ℕ) : ℝ :=
  (1 / 2) * (1 - Real.cos (2 * Real.pi * (k : ℝ) / ((L : ℝ) - 1)))

/-- Statement 1: Colored noise integrated strength D0 = sigma_n^2 * tau_n^2 / 2 and
    Pade oddness, zero-preservation, sublinearity |f(phi)| <= |phi|, and p=1 linearity. -/
def StatementNoiseAndPadeActivation : Prop :=
  (∀ sigmaN tauN : ℝ, 0 < sigmaN → 0 < tauN →
    let Dxi := sigmaN ^ 2 * tauN / 2
    let D0 := Dxi * tauN
    0 < D0 ∧ D0 = sigmaN ^ 2 * tauN ^ 2 / 2) ∧
  (∀ beta p phi : ℝ, 0 ≤ p → p ≤ 1 →
    padeAct beta p (-phi) = -padeAct beta p phi ∧
    padeAct beta p 0 = 0 ∧
    |padeAct beta p phi| ≤ |phi| ∧
    padeAct beta 1 phi = phi)

/-- Statement 2: Weak-disorder threshold splitting: exact O(q^4) cancellation of f5 at both
    lambda_{c,1} (coeff -5/24) and lambda_{c,2} (coeff -1/24), yielding (q_{c,2}/q_{c,1})^4 = 5
    and strict separation lambda_{c,2}^2 > lambda_{c,1}^2 when f3 != 0 and q > 0. -/
def StatementWeakDisorderThresholdSplitting : Prop :=
  (∀ q f3 f5 : ℝ,
    ∃ r1 r2 : ℝ,
      vDiffPoly (lam2C1Poly q f3 f5) q f3 f5 = -(5 / 24) * f3 ^ 2 * q ^ 4 + q ^ 5 * r1 ∧
      vDiffPoly (lam2C2Poly q f3 f5) q f3 f5 = -(1 / 24) * f3 ^ 2 * q ^ 4 + q ^ 5 * r2) ∧
  (∀ q f3 f5 : ℝ, f3 ≠ 0 → 0 < q →
    lam2C1Poly q f3 f5 < lam2C2Poly q f3 f5 ∧
    lam2C2Poly q f3 f5 - lam2C1Poly q f3 f5 = (1 / 3) * f3 ^ 2 * q ^ 2) ∧
  (∀ D0 tau f3 : ℝ, 0 < D0 → 0 < tau → f3 ≠ 0 →
    let q1_4 := (12 / 5 : ℝ) * D0 ^ 2 / (tau ^ 2 * f3 ^ 2)
    let q2_4 := (12 : ℝ) * D0 ^ 2 / (tau ^ 2 * f3 ^ 2)
    q2_4 / q1_4 = 5)

/-- Statement 3: Exact Poschl-Teller soliton ODE, energy conservation, ground bound state
    H psi_b = -3 tau^2 kappa^2 psi_b, and time-translation zero mode H (C') = 0 (L840-L866). -/
def StatementPoschlTellerSoliton : Prop :=
  ∀ tau kappa lam3 t : ℝ, 0 < tau → 0 < kappa → 0 < lam3 →
    -deriv (deriv (solitonC kappa lam3)) t +
      kappa ^ 2 * solitonC kappa lam3 t -
      lam3 * (solitonC kappa lam3 t) ^ 3 = 0 ∧
    (1 / 2) * (deriv (solitonC kappa lam3) t) ^ 2 -
      (1 / 2) * kappa ^ 2 * (solitonC kappa lam3 t) ^ 2 +
      (lam3 / 4) * (solitonC kappa lam3 t) ^ 4 = 0 ∧
    -tau ^ 2 * deriv (deriv (poschlTellerGround kappa)) t +
      poschlTellerPot tau kappa t * poschlTellerGround kappa t =
      -3 * tau ^ 2 * kappa ^ 2 * poschlTellerGround kappa t ∧
    -tau ^ 2 * deriv (deriv (deriv (solitonC kappa lam3))) t +
      poschlTellerPot tau kappa t * deriv (solitonC kappa lam3) t = 0

/-- Statement 4: Participation dimension D_PR(omega)/N relation to tau_corr, bounds in
    [(tau/tau_corr)^4, 1], and universal weak-disorder minimum f3^2 D0^2 / (3 tau^2) (L1092-L1110). -/
def StatementParticipationDimension : Prop :=
  (∀ tau tauCorr lamEff omega : ℝ,
    0 < tau → tau ≤ tauCorr → lamEff ^ 2 = 1 - tau ^ 2 / tauCorr ^ 2 →
    dprOverN tau lamEff omega =
      ((tau ^ 2 * omega ^ 2 + tau ^ 2 / tauCorr ^ 2) / (1 + tau ^ 2 * omega ^ 2)) ^ 2 ∧
    dprOverN tau lamEff 0 = (tau / tauCorr) ^ 4 ∧
    (tau / tauCorr) ^ 4 ≤ dprOverN tau lamEff omega ∧
    dprOverN tau lamEff omega ≤ 1) ∧
  (∀ tau f3 D0 kappa : ℝ, 0 < tau → 0 < D0 → f3 ≠ 0 →
    tau ^ 2 * kappa ^ 2 = |f3| * D0 / (Real.sqrt 3 * tau) →
    (tau ^ 2 * kappa ^ 2) ^ 2 = f3 ^ 2 * D0 ^ 2 / (3 * tau ^ 2))

/-- Statement 5: Schrodinger-Lyapunov chaos equivalence E < 0 <-> Lambda_L > 0,
    non-negativity of four-point kernel Gamma^f, and exact Hann window norm sum 3(L-1)/8
    for L >= 4 (witnessed at L = 4, 5) with second-harmonic aliasing exception at L = 3 (L530, L1053, L1088). -/
def StatementChaosCriterionAndHannNorm : Prop :=
  (∀ tau lamL : ℝ, 0 < tau → -2 < lamL * tau →
    (schrodingerEnergy tau lamL < 0 ↔ 0 < lamL)) ∧
  (∀ tau lamEff omega : ℝ, 0 < 1 + tau ^ 2 * omega ^ 2 - lamEff ^ 2 →
    0 ≤ gammaBracket tau lamEff omega) ∧
  ((∑ k ∈ Finset.range 4, (hannWeight 4 k) ^ 2) = 3 * ((4 : ℝ) - 1) / 8 ∧
   (∑ k ∈ Finset.range 5, (hannWeight 5 k) ^ 2) = 3 * ((5 : ℝ) - 1) / 8 ∧
   (∑ k ∈ Finset.range 3, (hannWeight 3 k) ^ 2) = 1 ∧
   (∑ k ∈ Finset.range 3, (hannWeight 3 k) ^ 2) ≠ 3 * ((3 : ℝ) - 1) / 8)

theorem nonvacuous :
    ∃ tau kappa lam3 : ℝ, 0 < tau ∧ 0 < kappa ∧ 0 < lam3 ∧ 0 < solitonC kappa lam3 0 := by
  refine ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold solitonC
  norm_num

end BioProblems.ColoredNoiseSublinearRNNDynamics
