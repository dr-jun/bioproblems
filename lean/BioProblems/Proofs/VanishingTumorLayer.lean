import BioProblems.Statements.VanishingTumorLayer
open BioProblems.Statements.VanishingTumorLayer

/- State system, initial_data, THM_WELLPOSEDNESS_STATE, EQAggprima–terza, DEF_solution and foc_finale.
   https://arxiv.org/src/1903.04930 -/
namespace BioProblems.Proofs.VanishingTumorLayer
noncomputable section

open Filter
theorem solution_constraint (m f s : ℝ) : limitMean m f s ↔ m=s/3 ∧ f=2*s/3 := by
  unfold limitMean
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

-- Every sequence of regular slices approaching zero forces the same trace.
theorem solution_trace (m f s : ℕ → ℝ) (a b : ℝ)
    (eq : ∀ n, limitMean (m n) (f n) (s n))
    (hm : Tendsto m atTop (nhds a)) (hs : Tendsto s atTop (nhds b)) :
    a = b/3 := by
  have h : m = fun n => s n/3 := funext fun n => ((solution_constraint _ _ _).mp (eq n)).1
  rw [h] at hm
  exact tendsto_nhds_unique hm (hs.div_const 3)

theorem solution_incompatible (m f s : ℕ → ℝ) (eq : ∀ n, limitMean (m n) (f n) (s n))
    (hs : Tendsto s atTop (nhds 0)) : ¬ Tendsto m atTop (nhds 1) := by
  intro hm
  have := solution_trace m f s 1 0 eq hm hs
  norm_num at this

-- Positive relaxation, squared energy and integrated dissipation.
theorem solution_layer (a m s dm ds : ℝ) (h : a*dm = s-3*m) (k : ds=m-s) :
    a*m*dm + s*ds = -(m-s)^2 - 2*m^2 := by
  rw [mul_right_comm a m dm,h,k]
  ring

theorem solution_full_modes (l m s dm ds a f df : ℝ)
    (h : a*dm + df + l*m = s-m) (k : ds=m-(1+l)*s) (hf : m=df/2 + l*f) :
    a*m*dm+s*ds+l*f*df = -(m-s)^2 - df^2/2 - l*(m^2+s^2) := by
  linear_combination m*h + s*k - df*hf

theorem solution_terminal_pairing (p q a b u v : ℝ) :
    p*(a*u+v)-q*b*v = (a*p)*u+(p-b*q)*v ∧
    ((1:ℝ)-1/2*1) ≠ 1-1/2*0 := by
  exact ⟨by ring,by norm_num⟩

theorem solution_limit_terminal (p q b : ℝ) (hb : 0 < b)
    (e : p-b*q=1) (alg : q+p=0) : p=1/(1+b) ∧ p ≠ 0 := by
  have hp : p=1/(1+b) := by
    rw [eq_div_iff (by positivity : (1+b) ≠ 0)]
    linear_combination e + b*alg
  exact ⟨hp,by rw [hp]; positivity⟩

-- At fixed sigma the tracking term is independent of mu.
theorem solution_tracking (s m y b : ℝ) :
    b*(s-y)^2/2 - b*(m-y)^2/2 = b*(s-m)*(s+m-2*y)/2 ∧
    (1:ℝ)*(3-0)^2/2 ≠ 1*(1-0)^2/2 := by
  exact ⟨by ring, by norm_num⟩

end
end BioProblems.Proofs.VanishingTumorLayer
