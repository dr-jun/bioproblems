import BioProblems.Statements.GastricLymphomaToxicity
open BioProblems.Statements.GastricLymphomaToxicity

namespace BioProblems.Proofs.GastricLymphomaToxicity

/- PMC8003236 · §§2.3–2.6, Eqs. (1)–(4), §3.3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8003236/ -/
open MeasureTheory Set
theorem solution_total :
    (∫ x : ℝ, Real.exp (-(1/2:ℝ)*x^2)) / normFactor = 1 := by
  rw [integral_gaussian, show Real.pi / (1/2) = 2*Real.pi by ring]
  exact div_self nonvacuous.ne'

theorem solution_half :
    -tail 0 = -(1/2) ∧ corrected 0 = 1/2 := by
  have hh : tail 0 = 1/2 := by
    rw [tail,integral_gaussian_Ioi,show Real.pi / (1/2) = 2*Real.pi by ring]
    change normFactor/2/normFactor = 1/2
    have h := nonvacuous
    field_simp
  rw [corrected,hh]
  norm_num

theorem solution_monotone (x y : ℝ) (h : x ≤ y) : corrected x ≤ corrected y := by
  unfold corrected tail
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ nonvacuous.le) 1
  have hg : Integrable (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) := by
    by_contra hn
    have he := integral_undef hn
    rw [integral_gaussian] at he
    exact (ne_of_gt (by positivity)) he
  exact setIntegral_mono_set hg.integrableOn
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ hu => lt_of_le_of_lt h hu)

theorem solution_order (d e v w m r : ℝ) (hm : 0 < m) (hr : 0 < r)
    (h : d*v ≤ e*w) :
    corrected ((d*v/r-1)/m) ≤ corrected ((e*w/r-1)/m) := by
  exact solution_monotone _ _ (div_le_div_of_nonneg_right
    (by linarith [div_le_div_of_nonneg_right h hr.le]) hm.le)

theorem solution_discrepancy :
    ((1:ℝ)/2)^2 - ((1:ℝ)/2)^4 = 3/16 := by norm_num

theorem solution_volume_exponent (d n S : ℝ) (hd : 0 < d) (hn : 0 < n) (hs : 0 ≤ S) :
    d * (S / d^(1/n))^n = S^n := by
  rw [Real.div_rpow hs (by positivity), ← Real.rpow_mul hd.le,
    one_div_mul_cancel hn.ne', Real.rpow_one]
  field_simp

theorem solution_volume_bins {ι : Type} (I : Finset ι) (w b : ι → ℝ)
    (h : ∀ i ∈ I, 0 ≤ b i) (d n : ℝ) (hd : 0 < d) :
    (∑ i ∈ I, w i * ((b i/d)^(1/n))) = (∑ i ∈ I, w i * (b i)^(1/n))/d^(1/n) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Real.div_rpow (h i hi) hd.le, mul_div_assoc]

theorem solution_wrong_exponent :
    (2:ℝ) * ((1/2:ℝ)^2)^((1/4:ℝ)) ≠ 1 := by
  have h : ((1/2:ℝ)^2)^((1/4:ℝ)) > (1/2:ℝ) := by
    have hh := Real.rpow_lt_rpow_of_exponent_gt (show (0:ℝ)<1/2 by norm_num)
      (show (1/2:ℝ)<1 by norm_num) (show (2:ℝ)*(1/4)<1 by norm_num)
    rw [Real.rpow_one,Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),
      Real.rpow_two] at hh
    exact hh
  linarith

end BioProblems.Proofs.GastricLymphomaToxicity
