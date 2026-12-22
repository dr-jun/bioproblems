import BioProblems.Statements.StatinPhase
open BioProblems.Statements.StatinPhase

namespace BioProblems.Proofs.StatinPhase

/- PMC12300459 · Tables 1–7, phase solubility Eqs 1–2 · https://pmc-oa-opendata.s3.amazonaws.com/PMC12300459.1/PMC12300459.1.xml -/
theorem solution_steady (f r x : ℝ) (hf : 0 ≤ f) (hr : 0 ≤ r) :
    net f r x = 0 ↔ (f=0 ∧ r=0) ∨ (0 < f+r ∧ x=f/(f+r)) := by
  unfold net
  rcases (add_nonneg hf hr).eq_or_lt with h | h
  · have h₁ : f=0 := by linarith
    have h₂ : r=0 := by linarith
    simp [h₁,h₂]
  · rw [eq_div_iff h.ne']
    constructor
    · intro he; exact Or.inr ⟨h,by linarith⟩
    · rintro (⟨h₁,h₂⟩|⟨_,he⟩) <;> linarith
theorem solution_ambiguity (f x : ℝ) (hf : 0 < f) (hx : 0 < x) (hl : x < 1) :
    ∃ r : ℝ, 0 < r ∧ net f r x = 0 := by
  refine ⟨f*(1-x)/x,div_pos (mul_pos hf (sub_pos.mpr hl)) hx,?_⟩
  simp [net,hx.ne']
theorem solution_binding (K a l c d : ℝ) (hk : 0 < K) (_ha : 0 ≤ a) (hl : 0 ≤ l)
    (hc : 0 ≤ c) (hd : c < d) :
    K*(1+a*c)/(1+l*c) < K*(1+a*d)/(1+l*d) ↔ l < a := by
  have h := hc.trans hd.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : K*(1+a*d)*(1+l*c)-K*(1+a*c)*(1+l*d)= K*(d-c)*(a-l) := by ring
  rw [← sub_pos,e,mul_pos_iff_of_pos_left (mul_pos hk (sub_pos.mpr hd)),sub_pos]

end BioProblems.Proofs.StatinPhase
