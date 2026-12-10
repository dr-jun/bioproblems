import BioProblems.Statements.ReversibleBindingLyapunov

/-!
# BioProblems Proof: Reversible Drug-Receptor Binding Horn-Jackson Lyapunov Dissipation (H1)
Problem ID: `crn-global-attractor-conjecture`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.ReversibleBindingLyapunov

open BioProblems.Statements.ReversibleBindingLyapunov

theorem solution_H1 : TargetH1 := by
  intro kf kr e s c e_eq s_eq c_eq hkf hkr he hs hc hee hse hce hbal
  set A : ℝ := e * s / (e_eq * s_eq)
  set B : ℝ := c / c_eq
  have hA : 0 < A := div_pos (mul_pos he hs) (mul_pos hee hse)
  have hB : 0 < B := div_pos hc hce
  have hkfes : kf * e * s = kr * c_eq * A := by
    dsimp [A]
    have hne : e_eq * s_eq ≠ 0 := ne_of_gt (mul_pos hee hse)
    have h1 : kf * e * s * (e_eq * s_eq) = kf * e_eq * s_eq * (e * s) := by ring
    have h2 : kr * c_eq * (e * s / (e_eq * s_eq)) * (e_eq * s_eq) = kr * c_eq * (e * s) := by
      field_simp [hne]
    have h3 : kf * e * s * (e_eq * s_eq) =
        kr * c_eq * (e * s / (e_eq * s_eq)) * (e_eq * s_eq) := by
      rw [h1, hbal, h2]
    exact mul_right_cancel₀ hne h3
  have hkrc : kr * c = kr * c_eq * B := by
    dsimp [B]
    have hne : c_eq ≠ 0 := ne_of_gt hce
    field_simp [hne]
  have hfactor : kr * c - kf * e * s = kr * c_eq * (B - A) := by
    rw [hkrc, hkfes]
    ring
  have hkcpos : 0 < kr * c_eq := mul_pos hkr hce
  have hderiv : lyapunovDeriv kf kr e s c e_eq s_eq c_eq =
      (kr * c_eq) * ((B - A) * (Real.log A - Real.log B)) := by
    unfold lyapunovDeriv
    rw [hfactor]
    ring
  constructor
  · rw [hderiv]
    have hneg : (B - A) * (Real.log A - Real.log B) ≤ 0 := by
      rcases le_total A B with hAB | hBA
      · have hlog : Real.log A ≤ Real.log B := Real.log_le_log hA hAB
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hAB) (sub_nonpos.mpr hlog)
      · have hlog : Real.log B ≤ Real.log A := Real.log_le_log hB hBA
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hBA) (sub_nonneg.mpr hlog)
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hkcpos) hneg
  · rw [hderiv]
    constructor
    · intro h0
      have hprod : (B - A) * (Real.log A - Real.log B) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt hkcpos)
      have hAB : A = B := by
        rcases mul_eq_zero.mp hprod with hBA | hlog
        · linarith
        · have hleq : Real.log A = Real.log B := sub_eq_zero.mp hlog
          exact Real.log_injOn_pos hA hB hleq
      rw [hkfes, hkrc, hAB]
    · intro heq
      have hAB : B - A = 0 := by
        have hsub : kr * c - kf * e * s = 0 := by linarith
        rw [hfactor] at hsub
        exact (mul_eq_zero.mp hsub).resolve_left (ne_of_gt hkcpos)
      rw [hAB]
      ring

end BioProblems.Proofs.ReversibleBindingLyapunov
