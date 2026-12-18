import BioProblems.Statements.CmlEnergyLandscape

open BioProblems.Statements.CmlEnergyLandscape

/- eq:model_1, thm2.a, thm2.b, thm2.2_p, thm2.2, thm2.aaa
   https://arxiv.org/src/2503.13516 -/
namespace BioProblems.Proofs.CmlEnergyLandscape
noncomputable section

theorem solution_equilibrium {a b c d e g k m s u v x n : ℝ}
    (hn : n*(m*g+(m+k)*x) = v*(x+g)) :
    cubic a b c d e g k m s u v x * (x+g) =
      ((c*s-(d+e*x)*a*(1-b*x))*(x+g)+c*u*k*n*x)*(m*g+(m+k)*x) := by
  unfold cubic
  linear_combination -c*u*k*x*hn

theorem solution_exists (F : ℝ → ℝ) {b : ℝ} (hb : 0 < b) (hc : Continuous F)
    (hl : F 0 < 0) (hr : 0 < F b) : ∃ x ∈ Set.Ioo 0 b, F x = 0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo hb.le hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F 0) (F b) from ⟨hl,hr⟩)
  exact ⟨x,hx,he⟩

theorem solution_energy (a v f h w z r n : ℝ) :
    v*(-a*v-f-h*(n-r)) + f*v + (h*v*(n-r)+(w-z)*(r-n)) = diss a v w z n r := by
  unfold diss
  ring

theorem solution_strict {a v w z n r : ℝ} (ha : 0 < a)
    (hw : w < z ↔ n < r) (he : w = z ↔ n = r) :
    diss a v w z n r ≤ 0 ∧ (diss a v w z n r = 0 ↔ v = 0 ∧ n = r) := by
  unfold diss
  have hv := mul_nonneg ha.le (sq_nonneg v)
  rcases lt_trichotomy w z with h|h|h
  · have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr (hw.mp h))
    exact ⟨by linarith, iff_of_false (by linarith) (fun t => (hw.mp h).ne t.2)⟩
  · simp [h, he.mp h, ha.ne', hv]
  · have hr : r < n := lt_of_le_of_ne (not_lt.mp (mt hw.mpr h.not_gt)) (Ne.symm (mt he.mpr h.ne'))
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr hr)
    exact ⟨by linarith, iff_of_false (by linarith) (fun t => hr.ne' t.2)⟩

theorem solution_rh {a b d z q : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hq : 0 ≤ q) (h : 0 < d*z-q) :
    0 < (a+b+d)*(z+(a+b)*d)-(d*z-q) := by
  have hz : 0 < z := pos_of_mul_pos_right (by linarith : 0 < d*z) hd.le
  nlinarith [show 0 < (a+b)*z + (a+b+d)*(a+b)*d by positivity]

theorem solution_tangent (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ 4-27/(1+x)^2+32/(1+2*x)^2 ∧
    (4:ℝ)-27/(1+1/2)^2+32/(1+2*(1/2))^2 = 0 := by
  constructor
  · have e : 4-27/(1+x)^2+32/(1+2*x)^2 =
        (2*x-1)^2*(4*x^2+16*x+9)/((1+x)^2*(1+2*x)^2) := by
      field_simp
      ring
    rw [e]
    positivity
  · norm_num

end
end BioProblems.Proofs.CmlEnergyLandscape
