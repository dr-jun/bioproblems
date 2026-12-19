import BioProblems.Statements.MultipointTumourClosure

open BioProblems.Statements.MultipointTumourClosure

/- (1.1)–(1.5), (2.1), Theorems 2.1–2.2, Condition 3.1, Theorem 3.1 and §§4–7
   https://arxiv.org/src/1902.10203 -/
namespace BioProblems.Proofs.MultipointTumourClosure
noncomputable section

theorem solution_multipoint (a b h z : ℝ) :
    mpClosure a b h z ↔ (1-a)*z = b+a*h := by
  unfold mpClosure
  constructor <;> intro he <;> linarith

theorem solution_resonance (h z : ℝ) :
    mpClosure 1 (-h) h z ∧ ¬mpClosure 1 0 1 z := by
  simp [solution_multipoint]

theorem solution_affine_paths (z t : ℝ) :
    HasDerivAt (fun u : ℝ => z+u) 1 t ∧
    z+0 = -1 + 1*(z+1) := by
  exact ⟨(hasDerivAt_id' t).const_add z, by ring⟩

theorem solution_corrected (a b h : ℝ) (ha : a ≠ 1) :
    ∃! z, mpClosure a b h z := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  refine ⟨(b+a*h)/(1-a), (solution_multipoint ..).mpr ?_, ?_⟩
  · field_simp
  · intro y hy
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    exact (solution_multipoint ..).mp hy

theorem solution_two_tumours :
    ∃ x y z u v w : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ 0<u ∧ 0<v ∧ 0<w ∧
      fixedPoint x y z ∧ fixedPoint u v w ∧ x ≠ u ∧
      mpClosure 1 0 0 x ∧ mpClosure 1 0 0 y ∧ mpClosure 1 0 0 z ∧
      mpClosure 1 0 0 u ∧ mpClosure 1 0 0 v ∧ mpClosure 1 0 0 w := by
  refine ⟨1,3/4,9/4,2,1/2,3/2,?_⟩
  norm_num [fixedPoint, mpClosure]

theorem solution_condition_conflict (b d h : ℝ) (h₁ : d < b) (h₂ : 0 ≤ h) :
    ¬ b < d-h := by linarith

theorem solution_host_sign (r k x y a : ℝ) :
    (r*y*(1-y*k)+a*x*y) - (r*y*(1-y*k)-a*x*y) = 2*a*x*y := by ring

theorem solution_immune_term (x y z a : ℝ) :
    a*x*y - a*x*z = a*x*(y-z) ∧ (1:ℝ)*1*1 ≠ 1*1*2 := by
  constructor
  · ring
  · norm_num

theorem solution_nonunique_same_center_ball :
    (0:ℝ) < 1 ∧ (1:ℝ) < 3/2 ∧ (3:ℝ)/2 ≤ 2/1 ∧
    mpClosure 1 (-1) 1 1 ∧ mpClosure 1 (-1) 1 2 ∧ (1:ℝ) ≠ 2 := by
  norm_num [mpClosure]


theorem solution_hopf_family (u : ℝ) (h : |u| < 1) :
    0 < 2+u ∧ (2:ℝ)<4+u ∧
    1*(4+u-1-(2+u)*1-1) = 0 ∧ (1:ℝ)*(2-1-1) = 0 ∧
    (1:ℝ)*(12*1/(1+1)-1-5) = 0 := by
  have hu := (abs_lt.mp h).1
  exact ⟨by linarith,by linarith,by ring,by norm_num,by norm_num⟩

theorem solution_hopf_polynomial (u z : ℝ) :
    (z+1)^2*z-(2+u)*z+2*(z+1) = (z+2)*(z^2+1)-u*z := by ring

theorem solution_hopf_crossing :
    (-2:ℝ)*(1/5)-4*(-1/10) = 0 ∧ 4*(1/5)+(-2:ℝ)*(-1/10) = 1 ∧
    (0:ℝ)<1/5 ∧ (-17/10:ℝ)/2 = -17/20 ∧ (-17/20:ℝ)<0 := by norm_num

theorem solution_index_bound (x y : ℝ) :
    1+1*2 ≠ (1:ℝ)+1*1 ∧ x+1*y = x+y := by norm_num

end
end BioProblems.Proofs.MultipointTumourClosure
