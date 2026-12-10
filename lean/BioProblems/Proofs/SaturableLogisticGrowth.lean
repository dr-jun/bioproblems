import BioProblems.Statements.SaturableLogisticGrowth

namespace BioProblems.Proofs.SaturableLogisticGrowth

-- Biochemistry/kinetics: saturable Michaelis-Menten/Monod logistic term P/(k+P) (MathOverflow 273258)
-- Credit: @dr-jun

theorem solution_main : BioProblems.Statements.SaturableLogisticGrowth.Target := fun k hk =>
  ⟨fun P hP => ⟨div_nonneg hP (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
   by dsimp; field_simp; ring,
   fun P Q hP hPQ => (div_lt_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith),
   fun ε hε => ⟨k / ε, fun P hP => by
     have : 0 < k / ε := by positivity
     exact (lt_div_iff₀ (by linarith)).2 (by nlinarith [(div_le_iff₀ hε).1 hP])⟩⟩

end BioProblems.Proofs.SaturableLogisticGrowth
