import BioProblems.Statements.CystSourceContrast

namespace BioProblems.Proofs.CystSourceContrast
open BioProblems.Statements.CystSourceContrast

theorem solution_offset (p a t : ℝ) :
    p/t-(p-a)/t=a/t := by ring

theorem solution_reversal :
    (110:ℝ)/2>60/2 ∧ ((110:ℝ)-100)/2<(60-20)/2 := by norm_num

theorem solution_pressure (h k : ℝ) : headPressure h=headPressure k ↔ h=k := by
  unfold headPressure
  constructor <;> intro q <;> linarith

theorem solution_profiles (g p : ℝ) (hg : 23086 ≤ g) (hp : p ≤ 22879) :
    207/32 ≤ g/32-p/32 := by linarith

theorem solution_duplicates (g p : ℝ) (hg : g=719969-38206-29557) (hp : p=308431) :
    g/(18*32)>p/(17*32) ∧ g/18>719969/20 := by rw [hg,hp];norm_num

theorem solution_geometry (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    x/u < y/v ↔ x*v < y*u := div_lt_div_iff₀ hu hv

theorem solution_fluid (a b h : ℝ) : (a+h)-(b+h)=a-b := by ring

end BioProblems.Proofs.CystSourceContrast
