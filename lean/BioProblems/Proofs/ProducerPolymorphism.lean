import BioProblems.Statements.ProducerPolymorphism
open BioProblems.Statements.ProducerPolymorphism

/- Methods and Results, πC, πD, Eqs. (1)–(5), five stability cases.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3749558.1/PMC3749558.1.xml -/
namespace BioProblems.Proofs.ProducerPolymorphism
noncomputable section

theorem solution_endpoint (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    benefit2 x < benefit2 0 ∧ flow x (benefit2 x) (benefit2 0) < 0 := by
  have h : benefit2 x < benefit2 0 := by unfold benefit2; linarith
  exact ⟨h, mul_neg_of_pos_of_neg (mul_pos hx (sub_pos.mpr hu)) (sub_neg.mpr h)⟩
theorem solution_interior (x : ℝ) (hx : 0 < x) (hu : x < 1) (h : x ≠ 1/2) :
    (x-1/2)*flow x (benefit2 x) (5/18) < 0 := by
  rw [show (x-1/2)*flow x (benefit2 x) (5/18) = -(x*(1-x)*(x-1/2)^2/9) by
    unfold flow benefit2; ring]
  exact neg_lt_zero.mpr (div_pos (mul_pos (mul_pos hx (sub_pos.mpr hu))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) (by norm_num))
theorem solution_peak {f : ℝ → ℝ} {p c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hc : ContinuousOn f (Set.Icc p 1)) (hd : StrictAntiOn f (Set.Icc p 1)) :
    (∃ x ∈ Set.Ioo p 1, f x = c) ↔ f 1 < c ∧ c < f p := by
  have le := hp.2
  constructor
  · rintro ⟨x,⟨a,b⟩,rfl⟩
    exact ⟨hd ⟨a.le,b.le⟩ ⟨le,le_rfl⟩ b,hd ⟨le_rfl,le⟩ ⟨a.le,b.le⟩ a⟩
  · rintro ⟨a,b⟩
    obtain ⟨x,⟨l,u⟩,e⟩ := intermediate_value_Icc' le hc (show c ∈ Set.Icc (f 1) (f p) from ⟨a.le,b.le⟩)
    exact ⟨x,⟨l.lt_of_ne (by intro h; rw [← h] at e; linarith),
      u.lt_of_ne (by intro h; rw [h] at e; linarith)⟩,e⟩
theorem solution_logistic (s c z : ℝ) (hc : 0 < c) (hz : 0 < z) :
    s*z/(1+z)^2 = c ↔ (2*c*z+2*c-s)^2 = s^2-4*s*c := by
  have h : 0 < (1+z)^2 := by positivity
  rw [div_eq_iff h.ne']
  have hn := hc.ne'
  rw [← sub_eq_zero (a := (2*c*z+2*c-s)^2),show (2*c*z+2*c-s)^2-(s^2-4*s*c) =
      -4*c*(s*z-c*(1+z)^2) by ring]
  simp [hn, sub_eq_zero]
theorem solution_printed_cutoff : (2:ℝ)*1/(1+1)^2 = 1/2 ∧ 1-4*(1/2:ℝ)*2 < 0 := by norm_num

end
end BioProblems.Proofs.ProducerPolymorphism
