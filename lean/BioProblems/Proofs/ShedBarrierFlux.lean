import BioProblems.Statements.ShedBarrierFlux
open BioProblems.Statements.ShedBarrierFlux

namespace BioProblems.Proofs.ShedBarrierFlux

/- PMC4208831 · Modifications and improvements (1)–(3), (5), Figs. 3–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4208831/ -/
theorem solution_switch (L H a c x y : ℝ) (hg : L < H) (ha : 0 < a) (h : x < y) :
    perm L H (Real.exp (a*(y-c))) < perm L H (Real.exp (a*(x-c))) := by
  have h1 : Real.exp (a*(x-c)) < Real.exp (a*(y-c)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) ha)
  generalize Real.exp (a*(y-c)) = v at *
  have hx := Real.exp_pos (a*(x-c))
  generalize Real.exp (a*(x-c)) = u at *
  have hv := hx.trans h1
  have hf : u/(1+u) < v/(1+v) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold perm
  nlinarith [mul_pos (sub_pos.mpr hg) (sub_pos.mpr hf)]

theorem solution_competition (P Q U W B E : ℝ) :
    flux U W B E - flux P Q B E = (Q-W)*E - (P-U)*B := by
  unfold flux
  ring

theorem solution_threshold (P Q B E : ℝ) (hq : 0 < Q) :
    0 < flux P Q B E ↔ E < P*B/Q := by
  rw [lt_div_iff₀ hq, mul_comm E Q]
  exact sub_pos

theorem solution_saturation (M K t : ℝ) (hm : 0 < M) (hk : 0 < K) (ht : 0 ≤ t) :
    intox M K t < M ∧ (M/2 ≤ intox M K t ↔ K ≤ t) := by
  unfold intox
  rw [div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor
  · nlinarith
  · constructor
    · intro h
      by_contra! h'
      nlinarith [mul_pos hm (sub_pos.mpr h')]
    · intro h
      nlinarith [mul_nonneg hm.le (sub_nonneg.mpr h)]

end BioProblems.Proofs.ShedBarrierFlux
