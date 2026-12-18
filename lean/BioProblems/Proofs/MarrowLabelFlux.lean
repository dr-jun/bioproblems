import BioProblems.Statements.MarrowLabelFlux

open BioProblems.Statements.MarrowLabelFlux

/- Eqs. (1)–(5), (8), Figs. 2–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8072066.1/PMC8072066.1.xml -/
namespace BioProblems.Proofs.MarrowLabelFlux
noncomputable section

theorem solution_frequency (a k n m l x : ℝ) : label a k n m l x = a*(l*n-x*m) := by
  unfold label
  ring
theorem solution_pool (a b k r U D : ℝ) :
    r*((k-a)*U-b*D)=r*(k-a)*(U+D)-(k-a+b)*(r*D) := by ring
theorem solution_flux (b k r H D c S : ℝ) :
    r*(k*(H-D)-b*D)-c*(r*D-c*S)=
    r*k*H-(k+b+c)*(r*D-c*S)-(k+b)*c*S := by ring
theorem solution_threshold (k r m : ℝ) (hr : 0 < r) :
    0 ≤ (m-1)*r-k ↔ 1+k/r ≤ m := by
  rw [← le_sub_iff_add_le',div_le_iff₀ hr]
  constructor <;> intro h <;> linarith

end
end BioProblems.Proofs.MarrowLabelFlux
