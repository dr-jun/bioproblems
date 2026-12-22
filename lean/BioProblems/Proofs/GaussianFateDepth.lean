import BioProblems.Statements.GaussianFateDepth

noncomputable section
namespace BioProblems.Proofs.GaussianFateDepth
open BioProblems.Statements.GaussianFateDepth

theorem solution_entropy (r : ℝ) : info (-r) = info r := by simp [info]

theorem solution_information_order {p r : ℝ} (hp : 0 ≤ p) (hpr : p < r) (hr : r < 1) :
    info p < info r := by
  have h : Real.log (1-r^2) < Real.log (1-p^2) :=
    Real.log_lt_log (by nlinarith) (by nlinarith)
  unfold info
  linarith

theorem solution_well {b g : ℝ} (hb : 0 < b) (hg : g < 0) :
    ∃ x, well b g x (height b g) := by
  have h : 0 < -(3*b)/g := div_pos_of_neg_of_neg (by linarith) hg
  let x := Real.sqrt (-(3*b)/g)
  have hx : x^2 = -(3*b)/g := Real.sq_sqrt h.le
  have he : x^2*g = -(3*b) := (eq_div_iff hg.ne).mp hx
  refine ⟨x,hb,hg,Real.sqrt_pos.2 h,?_,?_,?_,?_⟩
  · unfold drift
    linear_combination x/3 * he
  · nlinarith
  · intro y
    have hi : 0 ≤ -g*(y^2-x^2)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    unfold U
    linear_combination hi/12 + (y^2-x^2)/6 * he
  · unfold U height
    rw [show x^4 = (x^2)^2 by ring,hx]
    field_simp
    ring

theorem solution_refutation :
    ∃ p r d e x y : ℝ, valid p d ∧ valid r e ∧ p < r ∧ info p < info r ∧
      well (beta d) (gamma p d) x (5/24) ∧ well (beta e) (gamma r e) y (5/8) ∧
      (5:ℝ)/24 < 5/8 := by
  obtain ⟨x,hx⟩ := solution_well (b:=beta (4/5)) (g:=gamma (3/5) (4/5))
    (by norm_num [beta]) (by norm_num [gamma])
  obtain ⟨y,hy⟩ := solution_well (b:=beta (3/5)) (g:=gamma (4/5) (3/5))
    (by norm_num [beta]) (by norm_num [gamma])
  refine ⟨3/5,4/5,4/5,3/5,x,y,nonvacuous.1,nonvacuous.2,by norm_num,
    solution_information_order (by norm_num) (by norm_num) (by norm_num),?_,?_,by norm_num⟩
  · convert hx using 1
    norm_num [height,beta,gamma]
  · convert hy using 1
    norm_num [height,beta,gamma]

theorem solution_corrected_taylor :
    height (beta (4/5)) (gamma (3/5) (4/5)/(4/5)^2) = 2/15 ∧
    height (beta (3/5)) (gamma (4/5) (3/5)/(3/5)^2) = 9/40 ∧ (2:ℝ)/15 < 9/40 := by
  norm_num [height,beta,gamma]

theorem solution_barrier_counter :
    U 1 (-3) 0-U 1 (-3) 1 = 1/4 ∧ (12:ℝ)^3/(192*(-3)^2) = 1 := by norm_num [U]

theorem solution_asymmetric_value {x a b g : ℝ} (h : g*x^2/3+a*x/2+b=0) :
    -(g*x^4/12+a*x^3/6+b*x^2/2) = (g*x^4+a*x^3)/12 := by
  linear_combination -x^2/2*h

theorem solution_linear_sign (r s v : ℝ) :
    -2*(-r^2/2)*s*v = r^2*s*v ∧ -2*(-(1:ℝ)^2/2)*1*1 ≠ -1 := by
  constructor
  · ring
  · norm_num

theorem solution_taylor_difference {r : ℝ} (h : r^2 ≠ 1) (z : ℝ) :
    r^2*(z^2-(1-r^2))/(2*(1-r^2)^2) -
    r^2*(z^2-(1-r^2)^2)/(2*(1-r^2)^2) = -r^4/(2*(1-r^2)) := by
  have h0 : 1-r^2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

theorem solution_depth_law {d r : ℝ} (h : valid r d) :
    height (beta d) (gamma r d) = 3*(1-d)/(2*d*(1+d)) := by
  rcases h with ⟨hr,_,hd,_,he⟩
  have he' : r^2=1-d^2 := by linarith
  unfold height beta gamma
  field_simp
  rw [he']
  ring

theorem solution_table_counter :
    let F := fun x : ℝ => -(x^3)+3*x^2-2*x
    F 0=0 ∧ F 1=0 ∧ F 2=0 ∧ (-3:ℝ)*2^2+6*2-2<0 ∧ (-3:ℝ)*1^2+6*1-2>0 := by
  norm_num

end BioProblems.Proofs.GaussianFateDepth
