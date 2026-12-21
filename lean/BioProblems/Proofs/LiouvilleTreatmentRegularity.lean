import BioProblems.Statements.LiouvilleTreatmentRegularity
open BioProblems.Statements.LiouvilleTreatmentRegularity

namespace BioProblems.Proofs.LiouvilleTreatmentRegularity

/- PMC13714371, (2.1)–(2.4), Theorem 2.1, Propositions 5–10, synthetic control experiments
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13714371.1/PMC13714371.1.xml -/

theorem solution_switch (d j u z t : ℝ) (hd : 0 < d) :
    HasDerivAt (switched d j u z) (j+u-d*switched d j u z t) t := by
  have he := ((hasDerivAt_id' t).const_mul (-d)).exp
  unfold switched
  convert! ((he.const_mul (z-(j+u)/d)).const_add ((j+u)/d)) using 1
  field_simp
  ring

theorem solution_jump (d j u z : ℝ) (hu : 0 < u) :
    switched d j u z 0 = switched d j 0 z 0 ∧
    j+u-d*switched d j u z 0 ≠ j+0-d*switched d j 0 z 0 := by
  have h : ∀ a, switched d j a z 0 = z := by
    intro a
    simp [switched]
  rw [h, h]
  exact ⟨rfl, by linarith⟩

theorem solution_rescaling (m r a y L : ℝ) (hm : 0 < m) (hr : 0 < r)
    (hl : 0 < L) :
    m/r*(a*(y/m)*(1-(y/m)/L)) = a/r*y*(1-y/(m*L)) ∧
    ((2:ℝ)*1/1)*1*(1-1/(2*1)) ≠ (1:ℝ)/1*1*(1-1/(2*1)) := by
  constructor
  · field_simp
  · norm_num

theorem solution_trace_obstruction (g : ℝ → ℝ) (h : ContinuousAt g 0)
    (hz : ∀ t : ℝ, 0 < t → g t = 0) : g 0 = 0 := by
  have hl : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    h.continuousWithinAt
  have he : g =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun _ ht => hz _ ht)
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' he.symm)

theorem solution_no_continuous_slope (g : ℝ → ℝ) (u : ℝ) (hu : 0 < u)
    (hl : ∀ t : ℝ, t < 0 → g t = 0) (hr : ∀ t : ℝ, 0 < t → g t = u) :
    ¬ ContinuousAt g 0 := by
  intro hc
  have a := solution_trace_obstruction (fun t => g (-t))
    (by simpa [Function.comp_def] using hc.comp_of_eq (continuousAt_id.neg) (neg_zero : -(0:ℝ) = 0))
    (fun t ht => hl _ (neg_neg_of_pos ht))
  have b := solution_trace_obstruction (fun t => g t-u)
    (hc.sub continuousAt_const) (fun t ht => by rw [hr t ht, sub_self])
  rw [neg_zero] at a
  linarith

end BioProblems.Proofs.LiouvilleTreatmentRegularity
