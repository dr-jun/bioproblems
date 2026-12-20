import BioProblems.Statements.TumorTerminalClock
open BioProblems.Statements.TumorTerminalClock

/- costfunct, DJ_tau, DJ_optim, DJ_optim_espl, ICEQAgg and final_foc_simply.
   https://arxiv.org/src/1906.03460 -/
namespace BioProblems.Proofs.TumorTerminalClock
noncomputable section

theorem solution_endpoints (T t d : ℝ) (hT : 0 < T) (ht : 0 ≤ t) (hu : t ≤ T) :
    timeVI T t d ↔ (t=0 → 0 ≤ d) ∧ (0<t → t<T → d=0) ∧ (t=T → d ≤ 0) := by
  constructor
  · intro h
    have h0 := h 0 le_rfl hT.le
    have h1 := h T hT.le le_rfl
    refine ⟨fun h' => ?_,fun l r => ?_,fun h' => ?_⟩
    · subst t
      nlinarith
    · by_cases hp : 0 < d
      · nlinarith
      · by_contra hn
        nlinarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hp) hn) (sub_pos.mpr r)]
    · subst t
      nlinarith
  · rintro ⟨h0,hi,h1⟩ s hs hs'
    rcases ht.eq_or_lt with h|h
    · exact mul_nonneg (h0 h.symm) (by linarith)
    rcases hu.eq_or_lt with e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (h1 e) (by linarith)
    simp [hi h e]

theorem solution_time_weight (b L t a : ℝ) (hb : 0 < b) :
    L + b*(t-a) = 0 ↔ t = a - L/b := by
  field_simp
  constructor <;> intro e <;> linarith

theorem solution_adjoint (A B D E K U V X W H : ℝ)
    (p : A+B-D-E = 0) (q : V+D-X = 0) (r : W+E-H = 0)
    (adj : A+B+V+W-X = K+U) : K+U=H := by
  linarith

theorem solution_projection_geometry :
    (1:ℝ) ∈ Set.Icc (1:ℝ) 2 ∧ (0:ℝ) ∉ Set.Icc (1:ℝ) 2 ∧
    ∀ x ∈ Set.Icc (1:ℝ) 2, 1^2 + (x-1)^2 ≤ x^2 := by
  refine ⟨by norm_num,by norm_num,fun x h => ?_⟩
  linarith [h.1]

theorem solution_initial_compatibility (V : ℝ) (hV : 0 < V)
    (I : ℕ → ℝ) (hn : ∀ n, I n = 0) :
    ¬ Filter.Tendsto I Filter.atTop (nhds (6*V)) := by
  intro h
  have e : I = fun _ => 0 := funext hn
  rw [e] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  linarith

theorem solution_compatible_mode (l a m dm d2m f df : ℝ) (ha : 0 < a)
    (e : a*dm + l*m = f) (de : a*d2m + l*dm = df) :
    a*d2m^2/2 + l*dm*d2m ≤ df^2/(2*a) ∧ dm=(f-l*m)/a := by
  constructor
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*a), ← de]
    nlinarith [sq_nonneg (l*dm)]
  · rw [eq_div_iff ha.ne']
    linarith

end
end BioProblems.Proofs.TumorTerminalClock
