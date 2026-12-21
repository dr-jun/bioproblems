import BioProblems.Statements.TumorFractionRecovery
open BioProblems.Statements.TumorFractionRecovery

namespace BioProblems.Proofs.TumorFractionRecovery

/- PMC10560657 · Eqs. 1–10 and 23–24, Identifiability, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10560657/ -/
theorem solution_jet {x r s w q p h a b d₁ d₃ d₃₂ d₄₂ d₅₃ : ℝ}
    (hx : 0 < x) (hr : 0 < r) (hs : 0 < s) (hw : 0 < w)
    (hq : q < 1) (hp : p < 1) (ha : a < 1) (hb : b < 1)
    (h₁ : d₁ = r*q*x)
    (h₃ : d₃ = transfer r q a*x)
    (h₃₂ : d₃₂ = s*p*d₃) (h₄₂ : d₄₂ = transfer s p b*d₃)
    (h₅₃ : d₅₃ = w*(1-h)*d₄₂) :
    q = d₁/(r*x) ∧ a = 1-d₃/(r*(1-q)*x) ∧ p = d₃₂/(s*d₃) ∧
    b = 1-d₄₂/(s*(1-p)*d₃) ∧ h = 1-d₅₃/(w*d₄₂) := by
  have hA := sub_pos.mpr ha
  have hB := sub_pos.mpr hb
  have hP := sub_pos.mpr hp
  have hQ := sub_pos.mpr hq
  unfold transfer at h₃ h₄₂
  have hD : 0 < d₃ := by rw [h₃]; positivity
  have hE : 0 < d₄₂ := by rw [h₄₂]; positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eq_div_iff (by positivity : r*x ≠ 0), h₁]; ring
  · apply (eq_sub_iff_add_eq).mpr
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff (by positivity : r*(1-q)*x ≠ 0), h₃]; ring
  · rw [eq_div_iff (by positivity : s*d₃ ≠ 0), h₃₂]; ring
  · apply (eq_sub_iff_add_eq).mpr
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff (by positivity : s*(1-p)*d₃ ≠ 0), h₄₂]; ring
  · apply (eq_sub_iff_add_eq).mpr
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff (by positivity : w*d₄₂ ≠ 0), h₅₃]; ring

theorem solution_flat (r q p b h s w : ℝ) :
    transfer r q 1 = 0 ∧ transfer s p b * transfer r q 1 = 0 ∧
    w*(1-h)*(transfer s p b * transfer r q 1) = 0 := by simp [transfer]

theorem solution_printed (s p b : ℝ) :
    b*(1-p)+transfer s p b-s*(1-p) = b*(1-p)*(1-s) := by unfold transfer; ring

theorem solution_counterexample : (1/2:ℝ)*(1-1/20)+transfer 10 (1/20) (1/2) ≠
    10*(1-1/20) := by norm_num [transfer]

theorem solution_repair (s p b : ℝ) :
    b*s*(1-p)+transfer s p b = s*(1-p) := by unfold transfer; ring

theorem solution_ratio {x y dx dy h f g : ℝ} (hx : 0 < x)
    (hi : dx = f*x-h*x) (hj : dy = g-h*y) :
    (dy*x-y*dx)/x^2 = g/x-f*(y/x) := by
  rw [hi,hj]
  field_simp
  ring

theorem solution_rates {r s w h u a v l m : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hw : 0 < w)
    (hz : 0 < a+u) (ht : 0 < s-(l+(r-a-u)+h)) :
    let z := r-a-u
    let q := z/r
    let p := (l+z+h)/s
    let k := (m+z)/w
    r*q = z ∧ s*p-h-z = l ∧ w*k-z = m ∧
    a/(a+u)*r*(1-q) = a ∧ v/(s-(l+z+h))*s*(1-p) = v := by
  dsimp
  have nz := hz.ne'
  have nt := ht.ne'
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

end BioProblems.Proofs.TumorFractionRecovery
