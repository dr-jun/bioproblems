import BioProblems.Statements.PredictiveCodingSpontaneousSpiking

/-!
# Formal Proofs for Spontaneous Activity as a Signature of Predictive Coding

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit (`Eq. 21` quiescent voltage nonzero steady-state offset) for Koren and Deneve (2017,
*PLoS Comput. Biol.* 13(1):e1005355, `PMC5293286.xml`).
-/

namespace BioProblems.PredictiveCodingSpontaneousSpiking

noncomputable section

open Finset

/-! ### Suite 1: Greedy Unregularized Spike-Emission Rule (`Eqs. 4-6`) -/

theorem solution_greedy_unregularized_spike_rule :
    (∀ {J : ℕ} (x xHat wi : Fin J → ℝ),
      sqError x (fun j => xHat j + wi j) - sqError x xHat =
        -2 * (∑ j : Fin J, wi j * (x j - xHat j)) + ∑ j : Fin J, (wi j) ^ 2) ∧
    (∀ {J : ℕ} (x xHat wi : Fin J → ℝ),
      sqError x (fun j => xHat j + wi j) < sqError x xHat ↔
        ∑ j : Fin J, wi j * (x j - xHat j) > (∑ j : Fin J, (wi j) ^ 2) / 2) := by
  have hdelta : ∀ {J : ℕ} (x xHat wi : Fin J → ℝ),
      sqError x (fun j => xHat j + wi j) - sqError x xHat =
        -2 * (∑ j : Fin J, wi j * (x j - xHat j)) + ∑ j : Fin J, (wi j) ^ 2 := by
    intro J x xHat wi
    unfold sqError
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hdelta, ?_⟩
  intro J x xHat wi
  have h := hdelta x xHat wi
  constructor <;> intro hlt <;> linarith

/-! ### Suite 2: Metabolically Regularized Cost & Exact Firing Threshold (`Eqs. 9-10, 17`) -/

theorem solution_regularized_cost_firing_threshold :
    (∀ {J N : ℕ} (x xHat : Fin J → ℝ) (w : Fin N → Fin J → ℝ) (r : Fin N → ℝ) (nu mu : ℝ) (i : Fin N),
      let xHat' : Fin J → ℝ := fun j => xHat j + w i j
      let r' : Fin N → ℝ := fun k => if k = i then r k + 1 else r k
      regCost x xHat' r' nu mu - regCost x xHat r nu mu =
        -2 * (voltage (w i) x xHat mu (r i) - firingThreshold (w i) nu mu)) ∧
    (∀ {J N : ℕ} (x xHat : Fin J → ℝ) (w : Fin N → Fin J → ℝ) (r : Fin N → ℝ) (nu mu : ℝ) (i : Fin N),
      let xHat' : Fin J → ℝ := fun j => xHat j + w i j
      let r' : Fin N → ℝ := fun k => if k = i then r k + 1 else r k
      regCost x xHat' r' nu mu < regCost x xHat r nu mu ↔
        voltage (w i) x xHat mu (r i) > firingThreshold (w i) nu mu) := by
  have hdiff : ∀ {J N : ℕ} (x xHat : Fin J → ℝ) (w : Fin N → Fin J → ℝ) (r : Fin N → ℝ) (nu mu : ℝ) (i : Fin N),
      let xHat' : Fin J → ℝ := fun j => xHat j + w i j
      let r' : Fin N → ℝ := fun k => if k = i then r k + 1 else r k
      regCost x xHat' r' nu mu - regCost x xHat r nu mu =
        -2 * (voltage (w i) x xHat mu (r i) - firingThreshold (w i) nu mu) := by
    intro J N x xHat w r nu mu i
    dsimp only
    unfold regCost voltage firingThreshold
    dsimp only
    have hsq := solution_greedy_unregularized_spike_rule.1 x xHat (w i)
    have hr1 : (∑ k : Fin N, if k = i then r k + 1 else r k) = (∑ k : Fin N, r k) + 1 := by
      have hd : (∑ k : Fin N, if k = i then r k + 1 else r k) - ∑ k : Fin N, r k = 1 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ k : Fin N, (if k = i then r k + 1 else r k) - r k = if k = i then (1 : ℝ) else 0 := by
          intro k; split_ifs <;> ring
        simp_rw [this]
        simp
      linarith
    have hr2 : (∑ k : Fin N, (if k = i then r k + 1 else r k) ^ 2) =
        (∑ k : Fin N, (r k) ^ 2) + 2 * r i + 1 := by
      have hd : (∑ k : Fin N, (if k = i then r k + 1 else r k) ^ 2) - ∑ k : Fin N, (r k) ^ 2 =
          2 * r i + 1 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ k : Fin N, (if k = i then r k + 1 else r k) ^ 2 - (r k) ^ 2 =
            if k = i then 2 * r k + 1 else 0 := by
          intro k; split_ifs <;> ring
        simp_rw [this]
        simp
      linarith
    have hsq' : sqError x (fun j => xHat j + w i j) =
        sqError x xHat - 2 * (∑ j : Fin J, w i j * (x j - xHat j)) + ∑ j : Fin J, (w i j) ^ 2 := by
      linarith
    rw [hsq', hr1, hr2]
    ring
  refine ⟨hdiff, ?_⟩
  intro J N x xHat w r nu mu i
  have h := hdiff x xHat w r nu mu i
  dsimp only at h ⊢
  constructor <;> intro hlt <;> linarith

/-! ### Suite 3: Exact Voltage ODE Reduction from Leaky State & Rate Equations (`Eqs. 11-15`) -/

theorem solution_voltage_ode_exact_derivation :
    ∀ {J N : ℕ} (w : Fin N → Fin J → ℝ) (x xHat s : Fin J → ℝ) (r o : Fin N → ℝ)
      (lam mu : ℝ) (i : Fin N),
      let xDot : Fin J → ℝ := fun j => -lam * x j + s j
      let xHatDot : Fin J → ℝ := fun j => -lam * xHat j + ∑ k : Fin N, w k j * o k
      let rDot : Fin N → ℝ := fun k => -lam * r k + o k
      (∑ j : Fin J, w i j * (xDot j - xHatDot j)) - mu * rDot i =
        -lam * voltage (w i) x xHat mu (r i) + (∑ j : Fin J, w i j * s j) -
          ∑ k : Fin N, lateralWeight w mu i k * o k := by
  intro J N w x xHat s r o lam mu i
  dsimp only
  unfold voltage lateralWeight
  have hswap : ∑ j : Fin J, w i j * (∑ k : Fin N, w k j * o k) =
      ∑ k : Fin N, (∑ j : Fin J, w i j * w k j) * o k := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hmu : ∑ k : Fin N, (if i = k then mu else 0) * o k = mu * o i := by
    have : ∀ k : Fin N, (if i = k then mu else 0) * o k = if k = i then mu * o k else 0 := by
      intro k; by_cases h : k = i
      · subst h; simp
      · have h' : i ≠ k := Ne.symm h; simp [h, h']
    simp_rw [this]; simp
  have hlat : ∑ k : Fin N, ((∑ j : Fin J, w i j * w k j) + if i = k then mu else 0) * o k =
      (∑ k : Fin N, (∑ j : Fin J, w i j * w k j) * o k) + mu * o i := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, hmu]
  have hlin : ∑ j : Fin J, w i j * (-lam * x j + s j - (-lam * xHat j + ∑ k : Fin N, w k j * o k)) =
      -lam * (∑ j : Fin J, w i j * (x j - xHat j)) + (∑ j : Fin J, w i j * s j) -
        ∑ j : Fin J, w i j * (∑ k : Fin N, w k j * o k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, hswap, hlat]
  ring

/-! ### Suite 4: Symmetric Positive-Definite Lateral Inhibition & Self-Reset Dominance (`Eq. 15`) -/

theorem solution_lateral_inhibition_psd_and_self_dominance :
    (∀ {J N : ℕ} (w : Fin N → Fin J → ℝ) (mu : ℝ) (i k : Fin N),
      lateralWeight w mu i k = lateralWeight w mu k i) ∧
    (∀ {J N : ℕ} (w : Fin N → Fin J → ℝ) (mu : ℝ) (v : Fin N → ℝ), 0 ≤ mu →
      0 ≤ ∑ i : Fin N, ∑ k : Fin N, v i * lateralWeight w mu i k * v k) ∧
    (∀ {J N : ℕ} (w : Fin N → Fin J → ℝ) (mu : ℝ) (i k : Fin N), 0 ≤ mu →
      (∑ j : Fin J, (w i j) ^ 2) = (∑ j : Fin J, (w k j) ^ 2) →
      |∑ j : Fin J, w i j * w k j| ≤ lateralWeight w mu i i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro J N w mu i k
    unfold lateralWeight
    have hs : ∑ j : Fin J, w i j * w k j = ∑ j : Fin J, w k j * w i j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hs]
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := Ne.symm h; simp [h, h']
  · intro J N w mu v hmu
    unfold lateralWeight
    have hsplit : ∑ i : Fin N, ∑ k : Fin N, v i * ((∑ j : Fin J, w i j * w k j) + if i = k then mu else 0) * v k =
        (∑ j : Fin J, (∑ i : Fin N, v i * w i j) ^ 2) + mu * ∑ i : Fin N, (v i) ^ 2 := by
      have h1 : ∀ i k : Fin N, v i * ((∑ j : Fin J, w i j * w k j) + if i = k then mu else 0) * v k =
          (∑ j : Fin J, (v i * w i j) * (v k * w k j)) + (if i = k then mu * (v i) ^ 2 else 0) := by
        intro i k
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by ring
        · split_ifs with h
          · subst h; ring
          · ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · calc ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin J, (v i * w i j) * (v k * w k j)
            = ∑ i : Fin N, ∑ j : Fin J, ∑ k : Fin N, (v i * w i j) * (v k * w k j) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ j : Fin J, ∑ i : Fin N, ∑ k : Fin N, (v i * w i j) * (v k * w k j) :=
                Finset.sum_comm
          _ = ∑ j : Fin J, (∑ i : Fin N, v i * w i j) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
    rw [hsplit]
    have h1 : 0 ≤ ∑ j : Fin J, (∑ i : Fin N, v i * w i j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ mu * ∑ i : Fin N, (v i) ^ 2 := mul_nonneg hmu (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · intro J N w mu i k hmu heq
    unfold lateralWeight
    simp only [↓reduceIte]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w i) (w k)
    rw [← heq] at hcs
    have hnn : 0 ≤ ∑ j : Fin J, (w i j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have habs : |∑ j : Fin J, w i j * w k j| ≤ ∑ j : Fin J, (w i j) ^ 2 := by
      have hsq : |∑ j : Fin J, w i j * w k j| ^ 2 ≤ (∑ j : Fin J, (w i j) ^ 2) ^ 2 := by
        rw [sq_abs, sq (∑ j : Fin J, (w i j) ^ 2)]; exact hcs
      nlinarith [abs_nonneg (∑ j : Fin J, w i j * w k j)]
    have hself : ∑ j : Fin J, w i j * w i j = ∑ j : Fin J, (w i j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hself]
    linarith

/-! ### Suite 5: Verbatim Audit of Two-Neuron Quiescent Voltage `Eq. (21)` (`PMC5293286.xml`) -/

theorem solution_verbatim_audit_eq21_quiescent_offset :
    -- Both printed and exact zero-drive formulas agree at reset `dt = 0` (`V_1 = -a^2/2`)
    (∀ a lam : ℝ, printedV1 a lam 0 = -(a ^ 2 / 2) ∧ exactZeroDriveV1 a lam 0 = -(a ^ 2 / 2)) ∧
    -- Exact difference identity: printed Eq. (21) exceeds exact zero-drive decay by `(a^2/2)*(1 - exp(-lam*dt))`
    (∀ a lam dt : ℝ,
      printedV1 a lam dt - exactZeroDriveV1 a lam dt = (a ^ 2 / 2) * (1 - Real.exp (-lam * dt))) ∧
    -- For any nonzero weight `a != 0` and positive elapsed time `lam * dt > 0`, printed Eq. (21) strictly exceeds exact decay
    -- and even turns strictly POSITIVE once `exp(-lam * dt) < 1/2` (crossing 0 instead of decaying to 0 from below!)
    (∀ a lam dt : ℝ, a ≠ 0 → 0 < lam * dt →
      exactZeroDriveV1 a lam dt < 0 ∧
      exactZeroDriveV1 a lam dt < printedV1 a lam dt ∧
      (Real.exp (-lam * dt) < 1 / 2 → 0 < printedV1 a lam dt)) := by
  refine ⟨fun a lam => by unfold printedV1 exactZeroDriveV1; simp; ring,
    fun a lam dt => by unfold printedV1 exactZeroDriveV1; ring, ?_⟩
  intro a lam dt ha hpos
  unfold printedV1 exactZeroDriveV1
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have he_pos : 0 < Real.exp (-lam * dt) := Real.exp_pos _
  have he_lt1 : Real.exp (-lam * dt) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨by nlinarith, by nlinarith, fun hhalf => by nlinarith⟩

end

end BioProblems.PredictiveCodingSpontaneousSpiking
