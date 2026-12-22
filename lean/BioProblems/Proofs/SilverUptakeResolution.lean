import BioProblems.Statements.SilverUptakeResolution
open BioProblems.Statements.SilverUptakeResolution

namespace BioProblems.Proofs.SilverUptakeResolution

/- PMC3771750 · Eqs. [1]–[4], Fig. 4A and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC3771750/ -/
theorem solution_secant (a b c x y : ℝ) :
    uptake a b c y - uptake a b c x = (y-x)*(a*(x+y)+b) := by
  unfold uptake
  ring
theorem solution_vertex (a b c x : ℝ) (ha : a < 0) :
    uptake a b c x ≤ uptake a b c (-b/(2*a)) := by
  have h : uptake a b c x - uptake a b c (-b/(2*a)) = a*(x-(-b/(2*a)))^2 := by
    unfold uptake
    field_simp [ha.ne]
    ring
  exact sub_nonpos.mp (h.trans_le (mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)))
theorem solution_resolution (a b c u v w x y z : ℝ) (h : x < y) (k : y < z)
    (hx : uptake a b c x = uptake u v w x)
    (hy : uptake a b c y = uptake u v w y)
    (hz : uptake a b c z = uptake u v w z) : a=u ∧ b=v ∧ c=w := by
  have s : a*(x+y)+b=u*(x+y)+v := by
    apply mul_left_cancel₀ (sub_pos.mpr h).ne'
    rw [← solution_secant a b c,← solution_secant u v w,hx,hy]
  have t : a*(y+z)+b=u*(y+z)+v := by
    apply mul_left_cancel₀ (sub_pos.mpr k).ne'
    rw [← solution_secant a b c,← solution_secant u v w,hy,hz]
  have e : a=u := by
    apply mul_right_cancel₀ (sub_pos.mpr (h.trans k)).ne'
    linarith
  subst u
  have f : b=v := by linarith
  subst v
  unfold uptake at hx
  exact ⟨rfl,rfl,by linarith⟩
theorem solution_two_ambiguity :
    uptake 1 200 1 15 = uptake 2 35 2251 15 ∧
    uptake 1 200 1 150 = uptake 2 35 2251 150 ∧
    uptake 1 200 1 80 ≠ uptake 2 35 2251 80 := by norm_num [uptake]
theorem solution_ionic_partition (m n h : ℝ) (hp : 0 < m+n) :
    h*m/(m+n)+h*n/(m+n)=h := by field_simp

end BioProblems.Proofs.SilverUptakeResolution
