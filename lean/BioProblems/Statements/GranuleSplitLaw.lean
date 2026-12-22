import Mathlib

namespace BioProblems.Statements.GranuleSplitLaw

/- PMC7867409 · Fig. 6E, binomial model and Formula A · https://pmc.ncbi.nlm.nih.gov/articles/PMC7867409/ -/
noncomputable def stepMean (r x : ℝ) : ℝ := r*x+(1-r)/2
noncomputable def conditional (r x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => stepMean r (conditional r x n)
noncomputable def lagCorr (r : ℝ) (n : ℕ) : ℝ :=
  ((1/2)*conditional r 1 n - 1/4)/(1/4)
noncomputable def pg (r z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1/2,z/2)
  | n+1 =>
    let p := pg r z n
    (((1+r)*p.1 + (1-r)*p.2)/2, z*((1-r)*p.1+(1+r)*p.2)/2)

/-- Numerator over 2^37 b^36 with the tail word counts grouped by changes. -/
def tailNumerator (a b : ℕ) : ℕ :=
  2*(b+a)^36*(b-a)^0 +
  56*(b+a)^35*(b-a)^1 +
  980*(b+a)^34*(b-a)^2 +
  9464*(b+a)^33*(b-a)^3 +
  78078*(b+a)^32*(b-a)^4 +
  432432*(b+a)^31*(b-a)^5 +
  2234232*(b+a)^30*(b-a)^6 +
  8294000*(b+a)^29*(b-a)^7 +
  30065750*(b+a)^28*(b-a)^8 +
  80520440*(b+a)^27*(b-a)^9 +
  217405188*(b+a)^26*(b-a)^10 +
  437182200*(b+a)^25*(b-a)^11 +
  910796250*(b+a)^24*(b-a)^12 +
  1405700352*(b+a)^23*(b-a)^13 +
  2309364864*(b+a)^22*(b-a)^14 +
  2762740992*(b+a)^21*(b-a)^15 +
  3626097552*(b+a)^20*(b-a)^16 +
  3362214240*(b+a)^19*(b-a)^17 +
  3549003920*(b+a)^18*(b-a)^18 +
  2523616480*(b+a)^17*(b-a)^19 +
  2145074008*(b+a)^16*(b-a)^20 +
  1141166752*(b+a)^15*(b-a)^21 +
  778068240*(b+a)^14*(b-a)^22 +
  294979104*(b+a)^13*(b-a)^23 +
  159780348*(b+a)^12*(b-a)^24 +
  39033904*(b+a)^11*(b-a)^25 +
  16514344*(b+a)^10*(b-a)^26 +
  1989680*(b+a)^9*(b-a)^27 +
  639540*(b+a)^8*(b-a)^28
theorem nonvacuous : stepMean (1/2) 1 = 3/4 ∧ stepMean (1/2) 0 = 1/4 := by
  norm_num [stepMean]

end BioProblems.Statements.GranuleSplitLaw
