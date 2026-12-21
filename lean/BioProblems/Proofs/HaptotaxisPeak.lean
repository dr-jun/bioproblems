import BioProblems.Statements.HaptotaxisPeak
open BioProblems.Statements.HaptotaxisPeak

namespace BioProblems.Proofs.HaptotaxisPeak

/- eq:define_R, eq:PDEu, eq:PDEuatbary, eq:TWbaryori, eq:TWbary, eq:lotMETWred
   https://arxiv.org/src/2310.19933 -/

theorem solution_factor :
    peakResidual 1 1 (1/20) (-2) (-1) ≠ 0 ∧
    peakResidual (1/10) 1 (1/20) (-2) (-1) = 0 := by norm_num [peakResidual]

theorem solution_transport (a c m e g k p u : ℝ)
    (h : -c*u+m*e*u = a*g) (hp : u+k*p = 0) :
    peakResidual a (c-m*e) p k g = 0 := by
  unfold peakResidual
  linear_combination h + (c-m*e)*hp

theorem solution_nonflat (a c p k g : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hg : g < 0) (hk : k ≤ 0) (h : peakResidual a c p k g = 0) :
    k < 0 ∧ 0 < p ∧ p*g < 0 := by
  unfold peakResidual at h
  have hneg : p*k < 0 := by
    apply neg_of_mul_neg_right _ hc.le
    rw [← mul_assoc]
    nlinarith
  have hpos : 0 < p := by
    by_contra! he
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos he hk)) hneg
  exact ⟨neg_of_mul_neg_right hneg hpos.le,hpos,mul_neg_of_pos_of_neg hpos hg⟩

theorem solution_flat (x : ℝ) (hx : x ≠ 0) : peak x < peak 0 := by
  simp only [peak, zero_pow, neg_zero, neg_neg_iff_pos, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true]
  positivity

theorem solution_tail (z : ℝ) (hz : 0 < z) : 0 < z/(1+z) ∧ z/(1+z) < 1 := by
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem solution_strict_peak_no_curvature :
    HasDerivAt peak 0 0 ∧ HasDerivAt (fun x : ℝ => -(4*x^3)) 0 0 := by
  constructor
  · unfold peak
    have h := ((hasDerivAt_id' (0:ℝ)).pow 4).neg
    norm_num at h
    exact h
  · have h := (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul (4:ℝ)).neg
    norm_num at h
    exact h

theorem solution_unbounded_edge (v : ℝ) (h : 0 < v) :
    0 < v/(1+v) ∧ v/(1+v) < 1 ∧
    (2/(1-v/(1+v)))*(v/(1+v)^2) = 2*(v/(1+v)) := by
  have hw := solution_tail v h
  refine ⟨hw.1,hw.2,?_⟩
  have he := sub_pos.mpr hw.2
  field_simp
  ring

end BioProblems.Proofs.HaptotaxisPeak
