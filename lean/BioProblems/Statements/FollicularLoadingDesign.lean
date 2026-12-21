import Mathlib

namespace BioProblems.Statements.FollicularLoadingDesign

/- PMC10654571, Eqs 1–5, Tables 1–3, F14 optimization and follicular targeting · https://doi.org/10.1038/s41598-023-47302-6 -/
def size (a b c d e f : ℝ) := 260000000-2100000*a+7000000*b+4000000*c+1700000*d-
    603700*e+669600*f-2800000*a*b-3500000*a*c-976300*a*d-1900000*a*e+
    2000000*a*f+4900000*b*c+4952*b*d+5200000*b*e-5300000*b*f-768900*c*d+
    6900000*c*e-1200000*c*f+13400000*d*e-9900000*d*f+8300000*e*f
def loadValue (a b c d e f : ℝ) :=
    1590000+26720*a-12410*b+5052*c-18130*d-6005*e+22040*f
theorem nonvacuous : size 1 (-1) 1 1 (-1) 1=225223148 := by norm_num [size]

end BioProblems.Statements.FollicularLoadingDesign
