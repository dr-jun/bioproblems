import BioProblems.Statements.CapsuleStretch
open BioProblems.Statements.CapsuleStretch

namespace BioProblems.Proofs.CapsuleStretch

/- Methods (1)–(5), 13 antipodal pairs, Fig. 3 and Figs. S3–S4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4597369.1/PMC4597369.1.xml -/

theorem solution_alignment (r t q : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hq : 0 < q) (ha : q < 1) :
    (r^2*q/lenSq r t q < q ↔ r < t) := by
  have hw := sub_pos.mpr ha
  have hL : 0 < lenSq r t q := by unfold lenSq; positivity
  rw [div_lt_iff₀ hL]
  unfold lenSq
  have hh : q*(r^2*q+t^2*(1-q))-r^2*q = (t-r)*((t+r)*q*(1-q)) := by ring
  rw [← sub_pos, hh, mul_pos_iff_of_pos_right (by positivity)]
  exact sub_pos

theorem solution_length (r t q : ℝ) (hr : 0 < r) (h : r < t) :
    (1 < lenSq r t q ↔ q < (t^2-1)/(t^2-r^2)) := by
  rw [lt_div_iff₀ (by nlinarith : 0 < t^2-r^2)]
  unfold lenSq
  constructor <;> intro a <;> linarith

theorem solution_axial (r t : ℝ) : lenSq r t 1=r^2 ∧ lenSq r t 0=t^2 ∧
    (∀ q, lenSq r r q=r^2) := by
  unfold lenSq
  exact ⟨by ring,by ring,fun _ => by ring⟩

theorem solution_radial_exception (r t : ℝ) (hr : 0 < r) (hu : r < 1) :
    lenSq r t 1 < 1 ∧ r^2/lenSq r t 1=1 := by
  rw [(solution_axial r t).1]
  exact ⟨by nlinarith,div_self (by positivity)⟩

end BioProblems.Proofs.CapsuleStretch
