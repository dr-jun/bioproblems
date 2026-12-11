import Mathlib

/-!
# Sodium–Potassium Ion Dynamics, Electrogenic ATPase Cancellation, and Seizure Excitability

Source: Cressman JR Jr, Ullah G, Ziburkus J, Schiff SJ, Barreto E (2009),
*The influence of sodium and potassium dynamics on excitability, seizures, and the stability
of persistent states: I. Single neuron dynamics*, Journal of Computational Neuroscience
26(2):159–170 (`DOI: 10.1007/s10827-008-0132-4`, `PMID: 19169801`, `PMC2704057`).

We formalize the slow ion-concentration dynamical system (Eqs. 2–5, 10) governing extracellular
potassium `[K]_o`, intracellular sodium `[Na]_i`, electrogenic `3:2` Na⁺/K⁺-ATPase pump `I_pump`,
glial buffering `I_glia`, extracellular diffusion `I_diff`, electroneutrality / volume
conservation (`[K]_i`, `[Na]_o`), and Nernst reversal potentials (`V_Na`, `V_K`):
1. **Pump & Glial Buffering Bounds and Strict Monotonicity**: `0 < I_pump < ρ` and
   `0 < I_glia < G_glia` globally, with `I_pump` strictly increasing in both `[Na]_i` and `[K]_o`
   and `I_glia` strictly increasing in `[K]_o`.
2. **Exact 3:2 Electrogenic Cancellation, Potassium Ceiling Trap & Quiescent Uniqueness**:
   The weighted ion rate `3 d[K]_o/dt - 2 β d[Na]_i/dt` identically cancels the nonlinear
   Na⁺/K⁺-ATPase pump `I_pump`; whenever potassium current satisfies `I_K ≥ -I_max`,
   `d[K]_o/dt < 0` strictly above `k_{o,∞} + γ I_max / ε`; and combined glial+diffusion clearance
   `I_glia + I_diff` is strictly increasing in `[K]_o`.
3. **Nernst Reversal-Potential Monotonicity Driving Seizure Initiation & Termination**:
   Accumulation of intracellular `[Na]_i` strictly decreases `V_Na` (depleting the sodium
   driving battery toward seizure termination), while both elevated `[K]_o` and elevated `[Na]_i`
   (via electroneutral `[K]_i` depletion) strictly raise `V_K` (depolarizing potassium reversal).
-/

namespace BioProblems.Statements.SeizureIonDynamics

/-- Positive biophysical parameters of the Cressman–Barreto ion-concentration model (Eqs. 2–5, 10). -/
structure IonParams where
  rho : ℝ
  Gglia : ℝ
  eps : ℝ
  beta : ℝ
  gamma : ℝ
  koInf : ℝ
  RTF : ℝ
  Ki0 : ℝ
  Nai0 : ℝ
  Nao0 : ℝ
  h_rho : 0 < rho
  h_Gglia : 0 < Gglia
  h_eps : 0 < eps
  h_beta : 0 < beta
  h_gamma : 0 < gamma
  h_koInf : 0 < koInf
  h_RTF : 0 < RTF
  h_Ki0 : 0 < Ki0
  h_Nai0 : 0 < Nai0
  h_Nao0 : 0 < Nao0

/-- Electrogenic Na⁺/K⁺-ATPase pump current (Eq. 2):
`I_pump([Na]_i, [K]_o) = ρ / ((1 + exp((25 - [Na]_i)/3)) * (1 + exp(5.5 - [K]_o)))`. -/
noncomputable def Ipump (p : IonParams) (Nai Ko : ℝ) : ℝ :=
  p.rho / ((1 + Real.exp ((25 - Nai) / 3)) * (1 + Real.exp (11 / 2 - Ko)))

/-- Glial extracellular potassium uptake current (Eq. 2):
`I_glia([K]_o) = G_glia / (1 + exp((18 - [K]_o) / 2.5))`. -/
noncomputable def Iglia (p : IonParams) (Ko : ℝ) : ℝ :=
  p.Gglia / (1 + Real.exp ((18 - Ko) / (5 / 2)))

/-- Extracellular potassium bath diffusion current (Eq. 2): `I_diff = ε ([K]_o - k_{o,∞})`. -/
def Idiff (p : IonParams) (Ko : ℝ) : ℝ :=
  p.eps * (Ko - p.koInf)

/-- Extracellular potassium ODE RHS (Eq. 2): `d[K]_o/dt = -γ I_K - 2 β I_pump - I_glia - I_diff`. -/
noncomputable def dKo (p : IonParams) (IK Nai Ko : ℝ) : ℝ :=
  -p.gamma * IK - 2 * p.beta * Ipump p Nai Ko - Iglia p Ko - Idiff p Ko

/-- Intracellular sodium ODE RHS (Eq. 4): `d[Na]_i/dt = (γ / β) I_Na - 3 I_pump`. -/
noncomputable def dNai (p : IonParams) (INa Nai Ko : ℝ) : ℝ :=
  (p.gamma / p.beta) * INa - 3 * Ipump p Nai Ko

/-- Electroneutrality conservation for intracellular potassium (Eq. 3):
`[K]_i = K_{i,0} + (Na_{i,0} - [Na]_i)`. -/
def Ki (p : IonParams) (Nai : ℝ) : ℝ :=
  p.Ki0 + (p.Nai0 - Nai)

/-- Volume-ratio conservation for extracellular sodium (Eq. 5):
`[Na]_o = Na_{o,0} - β ([Na]_i - Na_{i,0})`. -/
def Nao (p : IonParams) (Nai : ℝ) : ℝ :=
  p.Nao0 - p.beta * (Nai - p.Nai0)

/-- Sodium Nernst reversal potential (Eq. 10): `V_Na = (RT/F) ln([Na]_o / [Na]_i)`. -/
noncomputable def VNa (p : IonParams) (Nai : ℝ) : ℝ :=
  p.RTF * Real.log (Nao p Nai / Nai)

/-- Potassium Nernst reversal potential (Eq. 10): `V_K = (RT/F) ln([K]_o / [K]_i)`. -/
noncomputable def VK (p : IonParams) (Nai Ko : ℝ) : ℝ :=
  p.RTF * Real.log (Ko / Ki p Nai)

/-- Target 1: Strict positivity, saturation ceilings, and monotonicity of `I_pump` and `I_glia`. -/
def TargetPumpGliaProperties : Prop :=
  (∀ (p : IonParams) (Nai Ko : ℝ), 0 < Ipump p Nai Ko ∧ Ipump p Nai Ko < p.rho) ∧
  (∀ (p : IonParams) (Ko : ℝ), 0 < Iglia p Ko ∧ Iglia p Ko < p.Gglia) ∧
  (∀ (p : IonParams) (Nai1 Nai2 Ko : ℝ), Nai1 < Nai2 → Ipump p Nai1 Ko < Ipump p Nai2 Ko) ∧
  (∀ (p : IonParams) (Nai Ko1 Ko2 : ℝ), Ko1 < Ko2 → Ipump p Nai Ko1 < Ipump p Nai Ko2) ∧
  (∀ (p : IonParams) (Ko1 Ko2 : ℝ), Ko1 < Ko2 → Iglia p Ko1 < Iglia p Ko2)

/-- Target 2: Exact 3:2 electrogenic ATPase cancellation, extracellular K⁺ trapping ceiling,
and strict monotonicity of combined glial+diffusion potassium clearance. -/
def TargetElectrogenicCancellationAndTrap : Prop :=
  (∀ (p : IonParams) (IK INa Nai Ko : ℝ),
    3 * dKo p IK Nai Ko - 2 * p.beta * dNai p INa Nai Ko =
      -3 * p.gamma * IK - 2 * p.gamma * INa - 3 * Iglia p Ko - 3 * Idiff p Ko) ∧
  (∀ (p : IonParams) (IK Imax Nai Ko : ℝ),
    -Imax ≤ IK → p.koInf + p.gamma * Imax / p.eps ≤ Ko →
    dKo p IK Nai Ko < 0) ∧
  (∀ (p : IonParams) (Ko1 Ko2 : ℝ),
    Ko1 < Ko2 → Iglia p Ko1 + Idiff p Ko1 < Iglia p Ko2 + Idiff p Ko2)

/-- Target 3: Exact Nernst potential monotonicity driving seizure depolarization and termination. -/
def TargetNernstSeizureMonotonicity : Prop :=
  (∀ (p : IonParams) (Nai1 Nai2 : ℝ),
    0 < Nai1 → Nai1 < Nai2 → 0 < Nao p Nai2 → VNa p Nai2 < VNa p Nai1) ∧
  (∀ (p : IonParams) (Nai Ko1 Ko2 : ℝ),
    0 < Ko1 → Ko1 < Ko2 → 0 < Ki p Nai → VK p Nai Ko1 < VK p Nai Ko2) ∧
  (∀ (p : IonParams) (Nai1 Nai2 Ko : ℝ),
    Nai1 < Nai2 → 0 < Ko → 0 < Ki p Nai2 → VK p Nai1 Ko < VK p Nai2 Ko)

/-- Non-vacuity witness using the nominal Cressman et al. (2009) physiological parameters. -/
theorem nonvacuous : ∃ p : IonParams, 0 < Nao p p.Nai0 ∧ 0 < Ki p p.Nai0 := by
  refine ⟨{
    rho := 5 / 4, Gglia := 66, eps := 4 / 3, beta := 7, gamma := 33 / 100,
    koInf := 4, RTF := 2664 / 100, Ki0 := 140, Nai0 := 18, Nao0 := 144
    h_rho := by norm_num
    h_Gglia := by norm_num
    h_eps := by norm_num
    h_beta := by norm_num
    h_gamma := by norm_num
    h_koInf := by norm_num
    h_RTF := by norm_num
    h_Ki0 := by norm_num
    h_Nai0 := by norm_num
    h_Nao0 := by norm_num
  }, ?_, ?_⟩
  · unfold Nao; norm_num
  · unfold Ki; norm_num

end BioProblems.Statements.SeizureIonDynamics
