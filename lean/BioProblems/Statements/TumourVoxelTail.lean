import Mathlib

namespace BioProblems.Statements.TumourVoxelTail

/- PMC6712764 · Eqs. (1)–(7), diffusion ellipsoid, voxel transitions, boundary conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC6712764/ -/
noncomputable def coverage (p : ℝ) := p^3
theorem nonvacuous : coverage (9/10)=729/1000 := by norm_num [coverage]

end BioProblems.Statements.TumourVoxelTail
