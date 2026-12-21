import BioProblems.Statements.MitogenNicheDamping
open BioProblems.Statements.MitogenNicheDamping

namespace BioProblems.Proofs.MitogenNicheDamping

/- PMC6327111 · Fig. 5B–E, Methods S1 Eqs. 1–9 and 16–17 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6327111/ -/
theorem solution_damping (k w eta : ℝ) :
    2*eta=k+w ↔ eta=(k+w)/2 := by constructor <;> intro h <;> linarith
theorem solution_printed :
    (1+1:ℝ)^2-4*1*2<0 ∧ 0<(2*(1+1):ℝ)^2-4*1*2 := by norm_num
theorem solution_entropy (p t h L k c u S : ℝ)
    (hp : 0<p) (ht : 0<t) (hl : 0<L) :
    h/L*(1-S/t)*((2*p-1)*L*t)+(1-1/(2*p))*(k*(u-c)+h*S-2*h*p*t) =
    (1-1/(2*p))*(k*(u-c)+h*S*(1-2*p)) := by
  field_simp
  ring
theorem solution_modes (g K H L r : ℝ) :
    (g+2*r+K)*(r*(g+r)+K*(g+2*r)+H)-
      (r*(g+r)*K+H*(2*g+r+L))=gap g K H L r := by
  unfold gap
  ring
theorem solution_minimum (g K H L r : ℝ) (hg : 0<g) (hk : 0<K)
    (hh : 0<H) (hr : 0<r) : gap g K H L 0 < gap g K H L r := by
  unfold gap
  apply sub_pos.mp
  ring_nf
  positivity

end BioProblems.Proofs.MitogenNicheDamping
