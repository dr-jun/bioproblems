import BioProblems.Statements.WoundEnzymeSwitch
open BioProblems.Statements.WoundEnzymeSwitch

namespace BioProblems.Proofs.WoundEnzymeSwitch

/- PMC3131498, equations (2)–(15), Fig. 2 and sections 3–4.3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3131498/ -/
theorem solution_balances (c a b d k m n f g ec ea : ℝ) :
    (-c-a)+(c-k)+(a-n)+(k-b-d)+(b-m)+d+m+n=0 ∧
    (-c+k-b+m+f-ec)+(c-k)+(b-m)=f-ec ∧
    (-a+n-d+g-ea)+(a-n)+d=g-ea := by
  refine ⟨?_,?_,?_⟩ <;> ring

theorem solution_alternative_cap (s u v i w j p q s₀ u₀ v₀ q₀ : ℝ)
    (h : physicallyPossible s u v i w j p q)
    (hflux : s+u+v+q ≤ s₀+u₀+v₀+q₀) :
    q-q₀ ≤ s₀+u₀+v₀ := by
  obtain ⟨hs,hu,hv,_⟩ := h
  linarith

theorem solution_switched_budget (s u v i w j p q total wash : ℝ)
    (h : physicallyPossible s u v i w j p q)
    (hb : s+u+v+i+w+j+p+q+wash=total) :
    p+q ≤ total-wash ∧ (total=wash → p=0 ∧ q=0) := by
  obtain ⟨hs,hu,hv,hi,hw,hj,hp,hq⟩ := h
  refine ⟨by linarith, ?_⟩
  intro he
  constructor <;> linarith

theorem solution_switch_test (s u v s₀ u₀ v₀ converted old : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hb : s+u+v+converted=s₀+u₀+v₀)
    (ho : s₀+u₀+v₀ ≤ old) : converted ≤ old := by linarith

theorem solution_no_absolute_block (k integrated : ℝ)
    (hk : 0 < k) (hi : 0 < integrated) : 0 < k*integrated := mul_pos hk hi

end BioProblems.Proofs.WoundEnzymeSwitch
