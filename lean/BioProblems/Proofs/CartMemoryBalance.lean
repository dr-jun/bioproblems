import BioProblems.Statements.CartMemoryBalance
open BioProblems.Statements.CartMemoryBalance

namespace BioProblems.Proofs.CartMemoryBalance

/- PMC6662387, CTS-12-343-s001.docx, supplementary equations (1)–(9), especially (5),(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6662387/ -/
theorem solution_counterexample :
    leak 1 (1/2) 2 0 ≠ 0 ∧ (1:ℝ)*0*(1-1/2)=0 ∧ (1:ℝ)*2*(1-1/2)=1 := by
  norm_num [leak]

theorem solution_leak_iff (a f E M : ℝ) (ha : 0<a) (hf : f<1) :
    leak a f E M=0 ↔ M=E := by
  have h : leak a f E M = a*(1-f)*(M-E) := by unfold leak; ring
  rw [h,mul_eq_zero]
  simp [ne_of_gt (mul_pos ha (sub_pos.mpr hf)),sub_eq_zero]

theorem solution_repaired (baseE baseM i j u v a b f E M : ℝ) :
    (baseE-i+j-a*E*(1-f)+b*M*f)+(i-j)+
    (baseM-u+v+a*E*(1-f)-b*M*f)+(u-v)=baseE+baseM := by ring

theorem solution_boundary (a E f : ℝ) (ha : 0<a) (he : 0<E) (hf : f<1) :
    0 < a*E*(1-f) := mul_pos (mul_pos ha he) (sub_pos.mpr hf)

theorem solution_exchange_ratio (x w N E M : ℝ) (h : 0<x+w)
    (hs : E+M=N) (hb : x*E=w*M) : E=w*N/(x+w) ∧ M=x*N/(x+w) := by
  subst N
  constructor <;> rw [eq_div_iff h.ne'] <;> nlinarith

end BioProblems.Proofs.CartMemoryBalance
