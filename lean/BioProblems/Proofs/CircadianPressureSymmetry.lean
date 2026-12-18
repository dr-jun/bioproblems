import BioProblems.Statements.CircadianPressureSymmetry

open BioProblems.Statements.CircadianPressureSymmetry

namespace BioProblems.Proofs.CircadianPressureSymmetry

noncomputable section

theorem solution_pk (s b u e c : ℝ) :
    pk (s*b) u e (s*c) = s * pk b u e c := by unfold pk; ring

theorem solution_hill (s c k n : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (hk : 0 < k) :
    hill (s*c) (s*k) n = hill c k n := by
  unfold hill
  rw [Real.mul_rpow hs.le hc, Real.mul_rpow hs.le hk.le, ← mul_add]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hs n).ne'

/-- Scale a differentiable concentration trajectory without changing
the pressure vector field. No assumption of constant circadian rates. -/
theorem solution_trajectory (C : ℝ → ℝ) (t s b u e k n m i o p : ℝ)
    (hs : 0 < s) (hc : 0 ≤ C t) (hk : 0 < k)
    (h : HasDerivAt C (pk b u e (C t)) t) :
    HasDerivAt (fun z => s * C z) (pk (s*b) u e (s*C t)) t ∧
    bp m i (s*C t) (s*k) n o p = bp m i (C t) k n o p := by
  rw [solution_pk]
  refine ⟨h.const_mul s, ?_⟩
  unfold bp
  rw [solution_hill s (C t) k n hs hc hk]

theorem solution_anchor (s c : ℝ) (hc : 0 < c) :
    (s*c = c ↔ s = 1) := by
  simpa using (mul_left_inj' hc.ne' : s*c = 1*c ↔ s = 1)

/-- Independent Gaussian outputs with N times *per* output. -/
theorem solution_normalizer (k N rest : ℝ) :
    jointLL k N rest = printedLL N rest - (k-1)*N/2*Real.log (2*Real.pi) ∧
    jointLL k N rest = printedLL (k*N) rest := by
  unfold jointLL printedLL singleConst
  constructor <;> ring

theorem solution_counterexample : jointLL 2 1 0 < printedLL 1 0 := by
  have h := Real.log_pos (show 1 < 2*Real.pi by linarith [Real.pi_gt_three])
  unfold jointLL printedLL singleConst
  linarith

theorem solution_halfmax (i k n : ℝ) (hk : 0 < k) :
    i * hill k k n = i/2 ∧ (i * hill k k n = 1/2 ↔ i = 1) := by
  have h : 0 < k^n := Real.rpow_pos_of_pos hk n
  have hh : hill k k n = 1/2 := by
    unfold hill
    field_simp
    ring
  rw [hh]
  constructor
  · ring
  · constructor <;> intro hv <;> linarith

theorem solution_halfexample : (1/2)*hill 2 2 1 = 1/4 := by norm_num [hill]

end

end BioProblems.Proofs.CircadianPressureSymmetry
