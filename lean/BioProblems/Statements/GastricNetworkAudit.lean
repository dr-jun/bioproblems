import Mathlib

namespace BioProblems.Statements.GastricNetworkAudit

/- PMC4567168, Figs. 3–4, S3 Dataset pcbi.1004426.s004.zginml, logical model simulation and growth definition · https://pmc.ncbi.nlm.nih.gov/articles/PMC4567168/ -/
def strongPair (x y z : ℤ) : Prop := z < min x y
theorem nonvacuous : strongPair 3 4 1 := by unfold strongPair; norm_num

end BioProblems.Statements.GastricNetworkAudit
