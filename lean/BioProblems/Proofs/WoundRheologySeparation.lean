import BioProblems.Statements.WoundRheologySeparation
open BioProblems.Statements.WoundRheologySeparation

namespace BioProblems.Proofs.WoundRheologySeparation

/- PMC6279375 · Fig. 8, Fig. S5G, mechanical model (1)–(2) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6279375/ -/
theorem solution_asymptote {a k : ℝ} (ha : 0 < a) (_hk : 0 < k) (t : ℝ) :
    relax a k t < a := by
  unfold relax
  nlinarith [mul_pos ha (Real.exp_pos (-(t/k)))]

theorem solution_half {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    relax a k t=a/2 ↔ t=k*Real.log 2 := by
  have h : Real.exp (-Real.log 2)=(1:ℝ)/2 := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]
  have h1 : relax a k t=a/2 ↔ Real.exp (-(t/k))=1/2 := by
    unfold relax
    constructor
    · intro he
      apply mul_left_cancel₀ ha.ne'
      linarith
    · intro he
      rw [he]
      ring
  rw [h1,← h,Real.exp_eq_exp,neg_inj,div_eq_iff hk.ne',mul_comm]

theorem solution_identify {x y a q : ℝ} (hx : 0 < x) (hq : 0 < q) (hu : q < 1)
    (h₁ : x=a*(1-q)) (h₂ : y=a*(1-q^2)) :
    x < y ∧ y < 2*x ∧ q=y/x-1 ∧ a=x^2/(2*x-y) := by
  have e : y=x*(1+q) := by rw [h₁,h₂];ring
  have hh : y < 2*x := by nlinarith
  refine ⟨by nlinarith,hh,?_,?_⟩
  · rw [e]
    field_simp
    ring
  · rw [eq_div_iff (sub_pos.mpr hh).ne',h₁,h₂]
    ring

theorem solution_curvature {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hu : q < 1) :
    (a*(1-q^2))^2 > a*(1-q)*(a*(1-q^4)) := by
  have h : 0 < 1-q := by linarith
  have h1 : 0 < a^2*q*(1-q)^3*(1+q) := by positivity
  linarith

theorem solution_scale {c : ℝ} (hc : 0 < c) (f g v : ℝ) :
    c*f/(c*g)=f/g ∧ c*v/(c*g)=v/g := by
  constructor <;> field_simp

theorem solution_time_ratio {a k t : ℝ} (ha : 0 < a) (hk : 0 < k) (ht : 0 < t) :
    let x := relax a k t
    let y := relax a k (2*t)
    x < y ∧ y < 2*x ∧ Real.exp (-(t/k))=y/x-1 ∧ a=x^2/(2*x-y) := by
  have he : Real.exp (-(t/k)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ht hk))
  have hp : 0 < relax a k t := mul_pos ha (sub_pos.mpr he)
  refine solution_identify hp (Real.exp_pos _) he rfl ?_
  unfold relax
  rw [show -(2*t/k)= -(t/k)+ -(t/k) by ring,Real.exp_add,pow_two]

end BioProblems.Proofs.WoundRheologySeparation
