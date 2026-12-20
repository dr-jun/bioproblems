import BioProblems.Statements.InvasionItoFlux
open BioProblems.Statements.InvasionItoFlux

namespace BioProblems.Proofs.InvasionItoFlux

/- Sect. 2 critical question, Eqs. (1)–(5), (6)–(21), tests (22)–(26), (34)–(37).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10271912.1/PMC10271912.1.xml -/

theorem solution_flux_iff (A D G b Q : ℝ) :
    (∀ u p : ℝ, FluxJet A D u p = b*u-(G*u+Q*p)) ↔
    b=A+G ∧ Q=D := by
  unfold FluxJet
  constructor
  · intro h
    exact ⟨by linarith [h 1 0], by linarith [h 0 1]⟩
  · rintro ⟨rfl,rfl⟩ u p
    ring

theorem solution_all_jets {d : ℕ} (b a : Fin d → ℝ) (Q D : Fin d → Fin d → ℝ)
    (h : ∀ (g : Fin d → ℝ) (H : Fin d → Fin d → ℝ),
      (∑ i, (b i - a i)*g i) + (∑ i, ∑ j, (Q i j / 2 - D i j)*H i j) = 0) :
    b=a ∧ ∀ i j, Q i j=2*D i j := by
  constructor
  · funext i
    have hi := h (fun j => if j=i then 1 else 0) (fun _ _ => 0)
    simpa [mul_ite, sub_eq_zero] using hi
  · intro i j
    have hij := h (fun _ => 0) (fun k l => if k=i then (if l=j then 1 else 0) else 0)
    simp [mul_ite] at hij
    linarith

theorem solution_negative_diffusion :
    ¬ ∃ a b : ℝ, a^2+b^2=1*(-1)^7 := by
  rintro ⟨a,b,h⟩
  nlinarith [sq_nonneg a,sq_nonneg b]

theorem solution_repaired_noise {b x : ℝ} (h : 0 ≤ b*x^7) :
    (Real.sqrt (2*b*x^7))^2=2*(b*x^7) := by
  rw [mul_assoc,Real.sq_sqrt (by positivity)]

theorem solution_flux_boundary (u n : ℝ) (hu : u ≠ 0) (hn : n ≠ 0) :
    -n*u ≠ 0 ∧ -n*u-(-n*u)=0 := ⟨mul_ne_zero (neg_ne_zero.mpr hn) hu,sub_self _⟩

end BioProblems.Proofs.InvasionItoFlux
