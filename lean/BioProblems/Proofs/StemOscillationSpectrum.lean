import BioProblems.Statements.StemOscillationSpectrum
open BioProblems.Statements.StemOscillationSpectrum

/- Equations (1)–(3) and appendix Analysis of mathematical concepts in the cross-repressilator.
   https://arxiv.org/src/2105.13702 -/
namespace BioProblems.Proofs.StemOscillationSpectrum
noncomputable section

theorem solution_crossing (h a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gain h a b = 2 ↔ 2*(h-1)*a*b+(h-2)*(a+b)-2 = 0 := by
  unfold gain
  field_simp
  constructor <;> intro e <;> linarith

theorem solution_zero_frequency (h a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (gain h a b = 2 ∧ a/(1+a)=b/(1+b)) ↔ (a=b ∧ (h-1)*a=1) := by
  have eq : a/(1+a)=b/(1+b) ↔ a=b := by
    field_simp
    constructor <;> intro e <;> linarith
  rw [eq]
  constructor
  · rintro ⟨e,rfl⟩
    unfold gain at e
    field_simp at e
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,e⟩
    refine ⟨?_,rfl⟩
    unfold gain
    field_simp
    linarith

theorem solution_projection (h u v w : ℝ) (e : u+v+w = 0) :
    quad h v w - (quad h v w + quad h w u + quad h u v)/3 =
    (h-1)/2 * (u^2-(u^2+v^2+w^2)/3) := by
  rw [show w = -u-v by linarith]
  unfold quad
  ring

theorem solution_isolation (u v w : ℝ) (e : u+v+w = 0) :
    let s := u^2+v^2+w^2
    (u^2-s/3)^2 + (v^2-s/3)^2 + (w^2-s/3)^2 = s^2/6 := by
  rw [show w = -u-v by linarith]
  dsimp
  ring

theorem solution_decay_index (g d x : ℝ) (hg : 0 ≤ g) (h : x = 0) :
    0 ≤ g-d*x ∧ (1:ℝ)/8 - 1*1 < 0 := by
  subst x
  exact ⟨by simpa using hg,by norm_num⟩

theorem solution_exponent_index (a b : ℕ) (h : a=b) :
    (2:ℝ)^a = 2^b ∧ (2:ℝ)^1/(1+2^2) ≠ 2^2/(1+2^2) := by
  subst b
  norm_num

end
end BioProblems.Proofs.StemOscillationSpectrum
