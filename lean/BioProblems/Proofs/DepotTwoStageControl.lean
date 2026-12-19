import BioProblems.Statements.DepotTwoStageControl

open BioProblems.Statements.DepotTwoStageControl

/- Eqs. (1)–(7), Table 1, free switching time and 280-day maintenance
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5929575.1/PMC5929575.1.xml -/
namespace BioProblems.Proofs.DepotTwoStageControl
noncomputable section

theorem solution_affine (c x y u v : ℝ) :
    ham c x y u ≤ ham c x y v ↔ (x-y)*(u-v) ≤ 0 := by
  unfold ham
  constructor <;> intro h <;> nlinarith
theorem solution_bang (c x y u b : ℝ) (hu : 0 ≤ u) (hb : u ≤ b) :
    (y ≤ x → ham c x y 0 ≤ ham c x y u) ∧
    (x ≤ y → ham c x y b ≤ ham c x y u) := by
  constructor
  · intro h
    exact (solution_affine ..).mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  · intro h
    exact (solution_affine ..).mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem solution_link (x : ℝ) (h : x=1/2) : ¬ x<1/2 := by linarith
theorem solution_response (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    response a b-response a 0=b/((1+a+b)*(1+a)) := by
  unfold response
  simp only [add_zero]
  field_simp
  ring
theorem solution_floor (x d i s t : ℝ) (hx : 1 / 2 < x) (hd : 0<d)
    (hi : d/2 ≤ i) (hs : 0<s) (h : x*s+i/d*(1-s) ≤ t) (h₁ : s≤1) : 1 / 2 < t := by
  have hi' : 1/2 ≤ i/d := (le_div_iff₀ hd).mpr (by linarith)
  nlinarith
theorem solution_depot (u a b c d e : ℝ) :
    -u+(-a+b)+(-c+d)+(u+a+c-b-d-e)= -e := by ring

end
end BioProblems.Proofs.DepotTwoStageControl
