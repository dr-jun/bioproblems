import BioProblems.Statements.HypoxiaDoseEnvelope

open BioProblems.Statements.HypoxiaDoseEnvelope

/- Eqs. (1)–(13), Supplement references A and B
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13235518.1/PMC13235518.1.xml -/
namespace BioProblems.Proofs.HypoxiaDoseEnvelope
noncomputable section

theorem solution_no_minimum (a b s p x : ℝ) (hg : b < a) (hs : 0 < s)
    (hx : 0 < x) (hp : x ≤ p) :
    0 < x/2 ∧ x/2 ≤ p ∧ nextP a b s p (x/2) < nextP a b s p x := by
  refine ⟨by linarith, by linarith, ?_⟩
  unfold nextP
  linarith [mul_pos (mul_pos (sub_pos.mpr hg) hs) hx]
theorem solution_repair (v d u z : ℝ) (ht : u+z=v+d) (hv : u=v) : z=d := by linarith
theorem solution_labels (v d : ℝ) (h : 0 < v) : v/2+(d+v/2)=v+d ∧ v/2 ≠ v := by
  constructor <;> linarith
theorem solution_repack (p i m : ℝ) (hi : 0 ≤ i) :
    min p m + min i (max 0 (m-p)) + max 0 (m-p-i) = m := by
  simp only [min_def,max_def]
  split_ifs <;> linarith

end
end BioProblems.Proofs.HypoxiaDoseEnvelope
