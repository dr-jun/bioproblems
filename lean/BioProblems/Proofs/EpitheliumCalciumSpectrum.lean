import BioProblems.Statements.EpitheliumCalciumSpectrum
open BioProblems.Statements.EpitheliumCalciumSpectrum

namespace BioProblems.Proofs.EpitheliumCalciumSpectrum

/- arXiv:1901.07016, nondimensional Atri system, analysis of 3D model, matrices M₁ and M₂, Hill tension, Appendix Table 1 · https://arxiv.org/abs/1901.07016 -/
theorem solution_char (a l t j k w : ℝ) :
    (w-a)*(w+1)^2-l*t*(w+1)-j*k*(w+1)=
    (w+1)*(w^2+(1-a)*w+detPair a l t j k) := by unfold detPair; ring

theorem solution_repair (a l t j k w : ℝ) :
    (w-a)*(w+1)-(l*t+j*k)=w^2+(1-a)*w+detPair a l t j k := by unfold detPair;ring

theorem solution_cross (a l t j k ω : ℝ) (h : 0<ω) :
    (-ω^2+detPair a l t j k=0 ∧ (1-a)*ω=0) ↔ a=1 ∧ detPair a l t j k=ω^2 := by
  constructor
  · rintro ⟨h1,h2⟩
    have := (mul_eq_zero.mp h2).resolve_right h.ne'
    constructor <;> linarith
  · rintro ⟨ha,hd⟩
    rw [hd,ha]; constructor <;> ring

theorem solution_steady :
    let u : ℝ := 13000/889
    let b : ℝ := 111/1000
    let l : ℝ := 36707/35560
    u/2*(b+1)/2-(40/7)/(1/7+1)+l*10/11=0 ∧
    u/2*(1-b)/4-(40/7)*(1/7)/(1/7+1)^2=1 := by norm_num

theorem solution_counter :
    let u : ℝ := 13000/889
    let b : ℝ := 111/1000
    let l : ℝ := 36707/35560
    (-1-l*(10/121)) < 0 ∧
    detPair 1 l (10/121) (u*(b+1)/2) (-1/2)=29105/9779 ∧ (0:ℝ)<29105/9779 := by
  norm_num [detPair]

theorem solution_fold (a l t j k : ℝ) :
    detPair a l t j k=0 ↔ a+j*k+l*t=0 := by unfold detPair; constructor <;> intro h <;> linarith

end BioProblems.Proofs.EpitheliumCalciumSpectrum
