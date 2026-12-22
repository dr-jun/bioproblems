import BioProblems.Statements.LipidMembraneObservables
open BioProblems.Statements.LipidMembraneObservables

namespace BioProblems.Proofs.LipidMembraneObservables

/- PMC10641833 · Molecular dynamics observables (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC10641833/ -/
open Filter
theorem solution_offset (z p q r c : ℝ) :
    surface z (p+c) (q+c) (r+c)=surface z p q r := by unfold surface; ring
theorem solution_young (f a d l : ℝ) (ha : 0 < a) (hd : 0 < d) (hl : 0 < l) :
    (f/a)/(d/l)=f*l/(a*d) := by field_simp
theorem solution_area (k a v : ℝ) (hk : 0 < k) (ha : 0 < a) (hv : 0 < v) :
    0 < k*a/v ∧ (k*a/v)*v=k*a := ⟨by positivity,div_mul_cancel₀ _ hv.ne'⟩
theorem solution_order (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    -(1/2) ≤ (3*x-1)/2 ∧ (3*x-1)/2 ≤ 1 := by constructor <;> linarith
theorem solution_limit (d : ℝ) (r : ℝ → ℝ)
    (h : Tendsto (fun t => r t/t) atTop (nhds 0)) :
    Tendsto (fun t => estimate (4*d*t+r t) t) atTop (nhds d) := by
  have h' : Tendsto (fun t => d + r t/t/4) atTop (nhds d) := by
    simpa using (tendsto_const_nhds (x := d)).add (h.div_const 4)
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold estimate
  field_simp
theorem solution_printed :
    Tendsto (fun t : ℝ => 4*1*t) atTop atTop ∧
    (4:ℝ)*1*1 ≠ 4*1*2 ∧ (∀ t : ℝ, 0 < t → estimate (4*1*t) t=1) := by
  refine ⟨tendsto_id.atTop_mul_const' (by norm_num : (0:ℝ) < 4*1) |>.congr' ?_,by norm_num,?_⟩
  · filter_upwards with t
    exact mul_comm t _
  · intro t ht
    unfold estimate
    field_simp
theorem solution_mixing (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) :
    0 ≤ 100*a/(a+b) ∧ 100*a/(a+b) ≤ 100 := by
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hs]
  linarith

end BioProblems.Proofs.LipidMembraneObservables
