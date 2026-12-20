import BioProblems.Statements.TumorTraceCompatibility
open BioProblems.Statements.TumorTraceCompatibility

/- Equations (1)–(6), (18)–(29), (34)–(40).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5693401.1/PMC5693401.1.xml -/
namespace BioProblems.Proofs.TumorTraceCompatibility
noncomputable section

open Filter
theorem solution_corner (f : ℕ → ℝ) (h0 : Tendsto f atTop (nhds 0))
    (h1 : ∀ n, f n = 1) : False := by
  have h : f = fun _ => (1 : ℝ) := funext h1
  rw [h] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

theorem solution_homogeneous_neumann {mass factor : ℝ} (hm : 0 ≤ mass)
    (hf : 0 < factor) (bound : factor * mass ≤ 0) : mass=0 :=
  le_antisymm (nonpos_of_mul_nonpos_right bound hf) hm

theorem solution_no_flux_mass {mass uptake : ℝ} (hu : 0 < uptake)
    (bal : mass = 0 - uptake) : mass < 0 := by linarith

theorem solution_one_time (a b w t q : ℝ) :
    Growth (a-t*q) (b+q) w t = Growth a b w t := by unfold Growth; ring

theorem solution_active_times {a b c d w v t u : ℝ} (hw : w ≠ 0) (hv : v ≠ 0)
    (ht : t ≠ u) (h : Growth a b w t = Growth c d w t)
    (k : Growth a b v u = Growth c d v u) : a=c ∧ b=d := by
  have h1 := mul_left_cancel₀ hw h
  have h2 := mul_left_cancel₀ hv k
  change a+b*t=c+d*t at h1
  change a+b*u=c+d*u at h2
  have hb : b=d := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (b-d)*(t-u)=0 by linear_combination h1 - h2)).resolve_right
    exact sub_ne_zero.mpr ht
  rw [hb] at h1
  exact ⟨by linarith,hb⟩

end
end BioProblems.Proofs.TumorTraceCompatibility
