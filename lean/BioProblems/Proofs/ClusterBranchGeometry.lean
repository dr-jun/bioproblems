import BioProblems.Statements.ClusterBranchGeometry

noncomputable section
namespace BioProblems.Proofs.ClusterBranchGeometry
open BioProblems.Statements.ClusterBranchGeometry

theorem solution_area_gain {d a b : ℝ} (ha : 0<a) (hb : 0<b) (e : junction d a b) :
    d^2 < a^2+b^2 := by
  have h : (a^2+b^2)^3-(d^2)^3=a^2*b^2*((a-b)^2+2*(a^2+b^2)) := by
    rw [show (d^2)^3=(d^3)^2 by ring,e]
    ring
  have pos : 0<a^2*b^2*((a-b)^2+2*(a^2+b^2)) := by positivity
  by_contra! hg
  have n := pow_le_pow_left₀ (by positivity) hg 3
  linarith
theorem solution_balanced {d a b : ℝ} (ha : 0<a) (hb : 0<b) (e : junction d a b) :
    (a^2+b^2)^3≤2*(d^2)^3 ∧ ((a^2+b^2)^3=2*(d^2)^3 ↔ a=b) := by
  have z : 2*(d^2)^3-(a^2+b^2)^3=(a-b)^2*(a^4+2*a^3*b+2*a*b^3+b^4) := by
    rw [show (d^2)^3=(d^3)^2 by ring,e]
    ring
  have hp : 0<a^4+2*a^3*b+2*a*b^3+b^4 := by positivity
  constructor
  · exact sub_nonneg.mp (z.symm ▸ (by positivity : 0≤(a-b)^2*(a^4+2*a^3*b+2*a*b^3+b^4)))
  rw [eq_comm,← sub_eq_zero,z,mul_eq_zero,or_iff_left hp.ne',sq_eq_zero_iff,sub_eq_zero]
theorem solution_shape {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    aspect u v≤1 ∧ (aspect u v=1 ↔ u=v) := by
  have h : 0<(u+v)^2 := by positivity
  unfold aspect
  rw [div_le_iff₀ h,div_eq_iff h.ne']
  constructor
  · nlinarith [sq_nonneg (u-v)]
  constructor
  · intro e
    have z : (u-v)^2=0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro e
    rw [e]
    ring
theorem solution_triplet (p h : ℝ) :
    (2*p-h)-(1-(1-p)^2)=p^2-h := by ring

end BioProblems.Proofs.ClusterBranchGeometry
