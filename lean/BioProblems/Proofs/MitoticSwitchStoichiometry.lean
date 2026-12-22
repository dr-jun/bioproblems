import BioProblems.Statements.MitoticSwitchStoichiometry
open BioProblems.Statements.MitoticSwitchStoichiometry

namespace BioProblems.Proofs.MitoticSwitchStoichiometry

/- PMC13578713, supplementary 41540_2026_766_MOESM1_ESM.pdf, §§1–3, pp. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13578713/ -/
theorem solution_spurious (a b c d e f : ℝ) :
    published a b c d e f-(a-d-e)=c-e := by unfold published; ring

theorem solution_counter : published 0 0 1 0 0 0 ≠ 0 := by norm_num [published]

theorem solution_unique_repair (a b c d e f z : ℝ) :
    (c+f-b-e)+(a+b-d-f-z)=a-d-e ↔ z=c := by constructor <;> intro h <;> linarith

theorem solution_inhibitor (a b c d e f g h i j : ℝ) :
    (a+b-c-d-e)+(c+d+f-a-g)+(e+h-b-i-j)+(g+i+j-f-h)=0 := by ring

theorem solution_turnover (n r p : ℝ) (hn : 0<n) (hr : 0<r) (hp : 0<p) :
    n*r^2+p*(-r)^2>0 := by positivity

theorem solution_fixed_factor : (500:ℝ)+500*1 ≠ 500 ∧ ∀ t : ℝ, (500:ℝ)+0*t=500 := by
  norm_num

end BioProblems.Proofs.MitoticSwitchStoichiometry
