import BioProblems.Statements.CancerModuleStationarity

noncomputable section
namespace BioProblems.Proofs.CancerModuleStationarity
open BioProblems.Statements.CancerModuleStationarity

theorem solution_corner : update 0=0 ∧ ∀ t : ℝ, 0<t → t<1 → obj 0 < obj t := by
  refine ⟨by norm_num [update],?_⟩
  intro t h ht
  unfold obj
  nlinarith

theorem solution_interior {x : ℝ} (hx : 0<x) (hy : x<1) :
    update x-1/2 = (x-1/2)/(4*x*(1-x)+1) ∧ 1 < 4*x*(1-x)+1 := by
  have h : 0 < 4*x*(1-x) := by have := sub_pos.mpr hy; positivity
  constructor
  · unfold update
    have h0 : 4*x*(1-x)+1 ≠ 0 := by linarith
    rw [sub_eq_iff_eq_add, div_eq_iff h0, add_mul, div_mul_cancel₀ _ h0]
    ring
  · linarith

theorem solution_maximum (x : ℝ) : obj x ≤ obj (1/2) := by
  unfold obj
  nlinarith [sq_nonneg (x-1/2)]

theorem solution_beta_two : (3/5:ℝ)^2+(4/5:ℝ)^2=1 ∧
    ((3/5:ℝ)^2+(4/5:ℝ)^2)/(3/5+4/5) ≠ 1 := by norm_num

theorem solution_normalize {a b x y : ℝ} (h : a*x^2+b*y^2 ≠ 0) :
    x^2*(a/(a*x^2+b*y^2))+y^2*(b/(a*x^2+b*y^2))=1 := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
  ring

/-- Two disconnected edges, each of unit weight. Equal positive vertex scores. -/
theorem solution_positive_saddle {t : ℝ} (ht : 0<t) (hu : t<1/4) :
    (1/4:ℝ)*(2*(1/4)+1)/(2*(4*(1/4)^2)+1) = 1/4 ∧
    0<1/4-t ∧ 2*(1/4+t)+2*(1/4-t)=1 ∧
    2*(1/4+t)^2+2*(1/4-t)^2+1 > 4*(1/4:ℝ)^2+1 := by
  refine ⟨by norm_num,by linarith,by ring,?_⟩
  nlinarith [sq_pos_of_pos ht]

end BioProblems.Proofs.CancerModuleStationarity
