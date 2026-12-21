import BioProblems.Statements.ClonalHazardResolution
open BioProblems.Statements.ClonalHazardResolution

namespace BioProblems.Proofs.ClonalHazardResolution

/- PMC5367820, Eqs 1–4 and 8–14, Figs 2–3 · https://doi.org/10.1371/journal.pcbi.1005431 -/
theorem solution_injective (a g b A G B N : ℝ) (ha : 0<a) (hb : 0<b) (hn : 0<N)
    (h : jet a g b N = jet A G B N) : a=A ∧ g=G ∧ b=B := by
  simp only [jet, Prod.mk.injEq] at h
  obtain ⟨e,f,j⟩ := h
  have hba : b*a=B*A := by
    apply mul_left_cancel₀ hn.ne'
    simpa only [mul_assoc] using e
  rw [← e] at f j
  have hp : 0<N*b*a := by positivity
  have hg := mul_left_cancel₀ hp.ne' f
  have hh := mul_left_cancel₀ hp.ne' j
  rw [hg] at hh
  have he : a=A := by linarith
  rw [← he] at hba
  exact ⟨he,hg,mul_right_cancel₀ ha.ne' hba⟩
theorem solution_product (x a y b : ℝ) (h : x*a=y*b) (L : ℝ) :
    x*(a*L)=y*(b*L) := by rw [← mul_assoc,h,mul_assoc]

end BioProblems.Proofs.ClonalHazardResolution
