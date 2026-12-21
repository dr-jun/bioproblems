import BioProblems.Statements.LeukaemiaPersistence
open BioProblems.Statements.LeukaemiaPersistence

namespace BioProblems.Proofs.LeukaemiaPersistence

/- PMC11734627, Eqs 2.1–2.2, Table 1, Figs. 7–8 · https://doi.org/10.1098/rsos.241202 -/
theorem solution_lower (a b c : Bool) : 38 ≤ misses a b c := by
  cases a <;> cases b <;> cases c <;> norm_num [misses]
theorem solution_order : (4:ℝ)/29 < 20/40 ∧ (20:ℝ)/40 < 26/40 ∧
    ((26:ℝ)/40)/(4/29)=377/80 := by norm_num
theorem solution_centroid (a b u v : ℝ) (hu : 0<u) (hv : 0<v) :
    (u*a+v*b)/(u+v)-(a+b)/2=(u-v)*(a-b)/(2*(u+v)) := by
  field_simp
  ring
theorem solution_overlap (x y : ℝ) (h : 0<x) (k : 0<y) :
    0 < x/(x+y) ∧ x/(x+y)<1 := by
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

end BioProblems.Proofs.LeukaemiaPersistence
