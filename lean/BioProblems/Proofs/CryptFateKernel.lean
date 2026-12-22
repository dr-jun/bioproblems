import BioProblems.Statements.CryptFateKernel

noncomputable section
namespace BioProblems.Proofs.CryptFateKernel
open BioProblems.Statements.CryptFateKernel

theorem solution_neutral (i N l : ℝ) :
    mass (i-1) N l + mass (i+1) N l = 2*mass i N l := by unfold mass; ring

theorem solution_source (N l : ℝ) (h : 1<N) (hl : 0<l) :
    l*(2*mass 1 N l-mass 2 N l)=1 ∧ mass N N l = 0 := by
  have hN : 0<N := by linarith
  unfold mass
  constructor
  · field_simp; ring
  · simp

theorem solution_fixation (N l : ℝ) (hl : 0<l) :
    l*mass (N-1) N l = 1/N := by
  by_cases hn : N=0
  · simp [hn,mass]
  unfold mass; field_simp; ring

theorem solution_missing_factor (v : ℝ) :
    0 < v → 1 < v → (v^2/v ≠ v/v ∧ v^2/v = v) := by
  intro hv h
  have he : v^2/v=v := by field_simp
  rw [he,div_self hv.ne']
  exact ⟨ne_of_gt h,rfl⟩

theorem solution_two_site (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    p/(p+q)+q/(p+q)=1 ∧ 0<p/(p+q) ∧ p/(p+q)<1 := by
  have h : 0<p+q := by positivity
  exact ⟨by rw [← add_div,div_self h.ne'],by positivity,
    (div_lt_iff₀ h).mpr (by linarith)⟩

theorem solution_bias_recurrence (p q u v w : ℝ) (h : p*u+q*w=(p+q)*v) :
    p*(u-v) = q*(v-w) := by linarith

theorem solution_age_origin (R η l : ℝ) (hr : 0<R) (he : 0<η) (hl : 0<l) :
    0 < approxAge R η l 0 ∧ exactAge R η l 0 = 0 := by
  simp only [approxAge, exactAge,mul_zero,Real.exp_zero,sub_self,zero_div,and_true]
  positivity

theorem solution_age_ode (R η l t : ℝ) (he : 0<η) (hl : 0<l) :
    HasDerivAt (exactAge R η l) (R*Real.exp (η*t)-2*l*exactAge R η l t) t := by
  have hp : 0 < η+2*l := by positivity
  have g := (((hasDerivAt_id' t).const_mul η).exp.sub
    ((hasDerivAt_id' t).const_mul (-2*l)).exp).const_mul R
  convert g.div_const (η+2*l) using 1 <;> first | rfl | (unfold exactAge; field_simp; ring)

end BioProblems.Proofs.CryptFateKernel
