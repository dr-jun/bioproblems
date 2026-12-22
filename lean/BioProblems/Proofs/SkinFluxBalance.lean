import BioProblems.Statements.SkinFluxBalance

namespace BioProblems.Proofs.SkinFluxBalance
open BioProblems.Statements.SkinFluxBalance

theorem solution_series (p q r a b : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    faceFlux p q r a b = (r*a-b)/(1/q+r/p) := by
  have h : 0 < p+r*q := by positivity
  have h' : 0 < 1/q+r/p := by positivity
  unfold faceFlux
  field_simp

theorem solution_printed : 0 < faceFlux 1 1 1 1 0 + faceFlux 1 1 1 0 0 + 0 := by
  norm_num [faceFlux]

theorem solution_balance (i j k o : ℝ) : (i-j)+(j-k)+(k-o)+o=i := by ring

theorem solution_energy (a b c u v r s k : ℝ) (hr : 0 < r) (hs : 0 < s) :
    let j := u*(r*a-b)
    let l := v*(s*b-c)
    a*(-j) + b/r*(j-l) + c/(r*s)*(l-k*c) =
      -(u*(r*a-b)^2/r + v*(s*b-c)^2/(r*s) + k*c^2/(r*s)) := by
  dsimp
  field_simp
  ring

theorem solution_only_steady (a b c u v r s k : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k)
    (h : u*(r*a-b)^2/r + v*(s*b-c)^2/(r*s) + k*c^2/(r*s) = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 : 0 ≤ u*(r*a-b)^2/r := by positivity
  have h2 : 0 ≤ v*(s*b-c)^2/(r*s) := by positivity
  have h3 : 0 ≤ k*c^2/(r*s) := by positivity
  have hc : c=0 := by
    by_contra hne
    have : 0 < k*c^2/(r*s) := by positivity
    linarith
  subst c
  have hb : b=0 := by
    by_contra hne
    simp only [sub_zero] at *
    have : 0 < v*(s*b)^2/(r*s) := by positivity
    linarith
  subst b
  have ha : a=0 := by
    by_contra hne
    simp only [sub_zero] at *
    have : 0 < u*(r*a)^2/r := by positivity
    linarith
  exact ⟨ha,rfl,rfl⟩

theorem solution_match (k d h : ℝ) (hh : 0 < h) : k*h=d/h ↔ k*h^2=d := by
  rw [eq_div_iff hh.ne',mul_assoc,sq]

end BioProblems.Proofs.SkinFluxBalance
