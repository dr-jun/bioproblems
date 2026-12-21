import BioProblems.Statements.TransitDelayCrossing
open BioProblems.Statements.TransitDelayCrossing

namespace BioProblems.Proofs.TransitDelayCrossing

/- arXiv:1705.08396 · Stability Analysis, Thm. stab.prop.disc, char.eq.disc, char.eq.distr, Appendix coef.disc1–2 · https://arxiv.org/abs/1705.08396 -/
theorem solution_factor (z p c e r : ℝ) :
    (z+p)*(z+c*r)*(z+e*r)=z^3+(p+(c+e)*r)*z^2+
     (p*(c+e)*r+c*e*r^2)*z+p*c*e*r^2 := by ring
theorem solution_misprint : (1:ℝ)*1*(1/2)^2 ≠ 1*1*(1/2) := by norm_num
theorem solution_frequency (w a b : ℝ) :
    (-a*w^2)^2+(b*w-w^3)^2=modulusSq a b (w^2) := by unfold modulusSq; ring
theorem solution_unique (a b u v : ℝ) (hb : 0<b) (ha : 2*b≤a^2)
    (hu : 0≤u) (h : u<v) : modulusSq a b u < modulusSq a b v := by
  have h1 : 0<v := lt_of_le_of_lt hu h
  have eq : modulusSq a b v-modulusSq a b u=
      (v-u)*(v^2+u*v+u^2+(a^2-2*b)*(v+u)+b^2) := by unfold modulusSq; ring
  apply sub_pos.mp
  rw [eq]
  have hn := sub_nonneg.mpr ha
  have ht := sub_pos.mpr h
  positivity
theorem solution_zero_lag (c e r p : ℝ) (hc : 0<c) (he : 0<e) (hr : 0<r)
    (hp : 0<p) :
    (p+(c+e)*r)*(p*(c+e)*r+c*e*r^2) > p*c*e*r^2 := by
  apply sub_pos.mp
  ring_nf
  positivity

end BioProblems.Proofs.TransitDelayCrossing
