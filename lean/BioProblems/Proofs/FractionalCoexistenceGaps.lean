import BioProblems.Statements.FractionalCoexistenceGaps

open BioProblems.Statements.FractionalCoexistenceGaps

/- Eqs. (4)–(5), (31)–(37), Lemma 4.1 and Theorem 4.5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12381137.1/PMC12381137.1.xml -/
namespace BioProblems.Proofs.FractionalCoexistenceGaps
noncomputable section

theorem solution_factor (t : ℝ) :
 loss t = (1+2*t*(t-1)^2)/(1+t^2) := by
 unfold loss
 have hd : 1+t^2 ≠ 0 := by positivity
 field_simp
 ring

theorem solution_positive (t : ℝ) (ht : 0 ≤ t) : 0 < loss t := by
 rw [solution_factor]
 positivity

theorem solution_three (f : ℝ → ℝ) (hf : Continuous f) (hz : f 0 = 0)
 (hb : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x ∧ f x ≤ x/50) :
 ∃ u v w : ℝ, 0 < u ∧ u < 1 ∧ 1 < v ∧ v < 3 ∧ 3 < w ∧ w < 6 ∧
 net u (f u) = 0 ∧ net v (f v) = 0 ∧ net w (f w) = 0 := by
 let g : ℝ → ℝ := fun t => net t (f t)
 have hc : ContinuousOn g (Set.Ici 0) := by
   have hL : Continuous loss := by
     unfold loss
     exact (continuous_const.add (continuous_const.mul continuous_id')).sub
       ((continuous_const.mul (continuous_id'.pow 2)).div
         (continuous_const.add (continuous_id'.pow 2)) (fun t => by positivity))
   exact (((continuous_const.sub (continuous_id'.div_const 5)).continuousOn.sub
     (continuousOn_const.div hL.continuousOn (fun t ht => (solution_positive t ht).ne'))).sub hf.continuousOn)
 have h0 : 0 < g 0 := by norm_num [g, net, loss,hz]
 have h1 : g 1 < 0 := by
   norm_num [g,net,loss]
   linarith [(hb 1 (by norm_num)).1]
 have h3 : 0 < g 3 := by
   norm_num [g,net,loss]
   linarith [(hb 3 (by norm_num)).2]
 have h6 : g 6 < 0 := by
   norm_num [g,net,loss]
   linarith [(hb 6 (by norm_num)).1]
 have sub (a b : ℝ) (h : 0 ≤ a) : ContinuousOn g (Set.Icc a b) :=
   hc.mono (fun _ hx => h.trans hx.1)
 obtain ⟨u,hu,he⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ)≤1) (sub 0 1 le_rfl) (show (0:ℝ) ∈ Set.Ioo (g 1) (g 0) from ⟨h1,h0⟩)
 obtain ⟨v,hv,hi⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)≤3) (sub 1 3 (by norm_num)) (show (0:ℝ) ∈ Set.Ioo (g 1) (g 3) from ⟨h1,h3⟩)
 obtain ⟨w,hw,hj⟩ := intermediate_value_Ioo' (by norm_num : (3:ℝ)≤6) (sub 3 6 (by norm_num)) (show (0:ℝ) ∈ Set.Ioo (g 6) (g 3) from ⟨h6,h3⟩)
 exact ⟨u,v,w,hu.1,hu.2,hv.1,hv.2,hw.1,hw.2,he,hi,hj⟩

theorem solution_correction (a b k : ℝ) (h : b+k ≠ 0) : a-(b+k)*(a/(b+k)) = 0 := by
 field_simp
 ring

theorem solution_log_correction (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
 0 ≤ x-y-y*Real.log (x/y) := by
 have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
 have hl := mul_le_mul_of_nonneg_left h hy.le
 rw [mul_sub, mul_div_cancel₀ _ hy.ne'] at hl
 linarith

theorem solution_log_error : (1:ℝ)/2-1-Real.log (1/(1/2)) < 0 := by
 have h := Real.log_pos (show (1:ℝ)<1/(1/2) by norm_num)
 linarith

theorem solution_wrong_sign : (1:ℝ)-(1+1/2)*(1/(1-1/2)) ≠ 0 := by norm_num

end
end BioProblems.Proofs.FractionalCoexistenceGaps
