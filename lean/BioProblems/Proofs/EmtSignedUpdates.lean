import BioProblems.Statements.EmtSignedUpdates

namespace BioProblems.Proofs.EmtSignedUpdates

/- PMC12615684 · Modeling transcriptional perturbations, Eqs. (1)–(3), 26 nodes and 100 edges · https://pmc.ncbi.nlm.nih.gov/articles/PMC12615684/ -/
open BioProblems.Statements.EmtSignedUpdates

theorem solution_sign (x y h g u : ℝ) :
    energy (-x) y h g u - energy x y h g u = spinDelta x (h+u*y) := by
  unfold energy spinDelta
  ring

theorem solution_curl (x y h g u v : ℝ) :
    spinDelta x (h+u*y)+spinDelta y (g-v*x)-(spinDelta y (g+v*x)+spinDelta x (h-u*y))=4*x*y*(u-v) := by
  unfold spinDelta
  ring

theorem solution_integrable (x y h g u v : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    spinDelta x (h+u*y)+spinDelta y (g-v*x)=spinDelta y (g+v*x)+spinDelta x (h-u*y) ↔ u=v := by
  rw [← sub_eq_zero, solution_curl]
  simp [hx,hy,sub_eq_zero]

theorem solution_self (x h d : ℝ) :
    spinDelta x (h+d*x)+spinDelta (-x) (h-d*x)=4*d*x^2 := by unfold spinDelta; ring

theorem solution_alignment :
    -spinDelta 1 1 = -2 ∧ spinDelta 1 1=2 ∧ (1-(1:ℝ)*1*1)/2=0 ∧ (1-(-1:ℝ)*1*1)/2=1 := by
  norm_num [spinDelta]

theorem solution_ou (a d w : ℝ) (h : a^2 < 1) :
    variance a d w=w ↔ w=d^2 := by
  rw [← sub_eq_zero, show variance a d w - w = (a^2-1)*(w-d^2) by unfold variance; ring]
  simp [sub_eq_zero,ne_of_lt h]

theorem solution_scale :
    variance (1/2) (4/100) (4/100) ≠ 4/100 ∧
    variance (1/2) (4/100) ((4/100)^2) = (4/100)^2 := by norm_num [variance]

theorem solution_variance_target (a d : ℝ) (hd : 0 ≤ d) :
    variance a (Real.sqrt d) d = d := by
  unfold variance
  rw [Real.sq_sqrt hd]
  ring

theorem solution_lower_edge :
    (if -(1:ℝ)*0*(-1)>0 then (1:ℝ) else 0) = 0 ∧
    (1-(-1:ℝ)*1*1)/2 = 1 := by norm_num

theorem solution_directed_count (x y u v : ℝ) :
    (1-(-x)*u*y)/2+(1-y*v*(-x))/2-((1-x*u*y)/2+(1-y*v*x)/2)=x*y*(u+v) := by
  ring

end BioProblems.Proofs.EmtSignedUpdates
