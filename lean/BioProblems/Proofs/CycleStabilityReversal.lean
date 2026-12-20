import BioProblems.Statements.CycleStabilityReversal
open BioProblems.Statements.CycleStabilityReversal

/- Deterministic Models, eqs:systemLV, ctr:lvPhase2, ctr:lvPhase3, eq:inclinacaoLvBio, eq:systemRep, Cycle stability conjecture and Moran process discussion.
   https://arxiv.org/src/2409.06867 -/
namespace BioProblems.Proofs.CycleStabilityReversal
noncomputable section

open Filter Topology
-- The third-phase coefficient (1,1) is increased by h.
theorem solution_average (h : ℝ) (hh : 0 < h) :
    0 < det (9+h) 7 9 7 ∧
    0 < (9+h)*7 - 9*7 := by
  unfold det
  constructor <;> linarith

-- Remainders a,b are second order in the averaged growth rates.
theorem solution_equilibrium (h a b : ℝ) :
    let x := 1+h*(a-b)
    let y := 1+(11*h+h^2*b-9*h*(a-b))/7
    (9+h)*x+7*y=16+12*h+h^2*a ∧ 9*x+7*y=16+11*h+h^2*b := by
  constructor <;> ring

-- For P = I - h M + h^2 B, det(I-P)/h^3 has a negative limit.
theorem solution_expansion (h a b c d : ℝ) :
    det (9*h-h^2*a) (7*h-h^2*b) (9*h-h^2*c) (7*h-h^2*d) =
    h^3 * (7*(c-a)+9*(b-d)+h*det a b c d) := by
  unfold det
  ring

theorem solution_instability (a b c d : ℝ → ℝ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (va : a 0=143/2) (vb : b 0=97/2) (vc : c 0=200/3) (vd : d 0=45) :
    ∀ᶠ h in 𝓝 (0:ℝ), 0 < h →
      det (9*h-h^2*a h) (7*h-h^2*b h) (9*h-h^2*c h) (7*h-h^2*d h) < 0 := by
  let f := fun h => 7*(c h-a h)+9*(b h-d h)+h*det (a h) (b h) (c h) (d h)
  have cf : ContinuousAt f 0 := by unfold f det; fun_prop
  have hf : f 0 < 0 := by norm_num [f,va,vb,vc,vd]
  filter_upwards [cf.eventually (gt_mem_nhds hf)] with h hneg hh
  rw [solution_expansion]
  exact mul_neg_of_pos_of_neg (by positivity) (show f h < 0 from hneg)

theorem solution_multiplier (a b c d : ℝ) (h : det (1-a) (-b) (-c) (1-d)<0) :
    ∃ x : ℝ, 1 < x ∧ det (x-a) (-b) (-c) (x-d)=0 := by
  let f := fun x : ℝ => det (x-a) (-b) (-c) (x-d)
  let r := 2+|a|+|d|+|b*c|
  have h1 : 1 ≤ r := by unfold r; linarith [abs_nonneg a,abs_nonneg d,abs_nonneg (b*c)]
  have ha : 1 ≤ r-a := by unfold r; linarith [le_abs_self a,abs_nonneg d,abs_nonneg (b*c)]
  have hd : |b*c|+1 ≤ r-d := by unfold r; linarith [le_abs_self d,abs_nonneg a]
  have hr : 0 ≤ f r := by
    unfold f det
    nlinarith [le_abs_self (b*c), abs_nonneg (b*c),
      mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ r-d by linarith [abs_nonneg (b*c)])]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc h1 (show ContinuousOn f _ by unfold f det; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f 1) (f r) from ⟨h.le,hr⟩)
  exact ⟨x,lt_of_le_of_ne hx.1 (fun e => h.ne (by rw [e]; exact hz)),hz⟩

theorem solution_survival (n p : ℝ) (h : n*p ≤ 1/2) (q : ℝ)
    (hu : 1-q ≤ n*p) : 1/2 ≤ q := by linarith

-- A second example: three distinct crossings, with delta = z^2.
theorem solution_geometry (δ : ℝ) (hd : 0 < δ) (hh : δ < 1) :
    0 < 2*δ/(2-δ) ∧
    (1-2/(12:ℝ))*5/(1-2/10) > 2 ∧
    (1-2/(6:ℝ))/(1-2/10) < 2 ∧
    (2*δ/(2-δ))*(2-1)/(2/(2-δ)-1)=2 ∧
    0 < 2-δ ∧ 2-δ < 10 := by
  have h : 0 < 2-δ := by linarith
  have k : 0 < 2/(2-δ)-1 := by
    rw [sub_pos,lt_div_iff₀ h]
    linarith
  refine ⟨by positivity, by norm_num, by norm_num, ?_, h, by linarith⟩
  rw [div_eq_iff k.ne']
  field_simp
  ring

theorem solution_back_bound (δ y S : ℝ) (hd : 0<δ) (hh : δ<1)
    (hy : 1≤y) (hs : 1+y ≤ S) :
    (2*δ/(2-δ))*(S-1)/(S/(2-δ)-1)/y ≤ 2*δ*(1+1/(y-1+δ)) := by
  have ha : 0 < 2-δ := by linarith
  have hb : 0 < S-2+δ := by linarith
  have hc : 0 < y-1+δ := by linarith
  have he : 0 < S/(2-δ)-1 := by rw [sub_pos,lt_div_iff₀ ha]; linarith
  have h0 : 0 < y := by linarith
  have eq : (2*δ/(2-δ))*(S-1)/(S/(2-δ)-1) = 2*δ*(1+(1-δ)/(S-2+δ)) := by
    rw [div_eq_iff he.ne']
    field_simp
    ring
  rw [eq,div_le_iff₀ h0]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hy)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ hb hc]
  nlinarith [mul_pos hd hc]

theorem solution_three_crossings (g : ℝ → ℝ) (hg : Continuous g) (a b c d : ℝ)
    (hab : a<b) (hbc : b<c) (hcd : c<d)
    (ha : 0<g a) (hb : g b<0) (hc : 0<g c) (hd : g d<0) :
    ∃ x y z, x<y ∧ y<z ∧ g x=0 ∧ g y=0 ∧ g z=0 := by
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' hab.le hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g b) (g a) from ⟨hb.le,ha.le⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc hbc.le hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g b) (g c) from ⟨hb.le,hc.le⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' hcd.le hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g d) (g c) from ⟨hd.le,hc.le⟩)
  exact ⟨x,y,z,lt_of_lt_of_le (lt_of_le_of_ne hx.2 (by rintro rfl; linarith)) hy.1,
    lt_of_lt_of_le (lt_of_le_of_ne hy.2 (by rintro rfl; linarith)) hz.1,ex,ey,ez⟩

end
end BioProblems.Proofs.CycleStabilityReversal
