import Mathlib

namespace BioProblems.Statements.BarcodeEnrichmentBias

/- PMC10521976 · Barcode growth rates, frequency filter and biological replicates · https://pmc.ncbi.nlm.nih.gov/articles/PMC10521976/ -/
noncomputable def enrichment (a A b B : ℝ) := (b/B)/(a/A)
theorem nonvacuous : enrichment 10 100 6 30=2 ∧ enrichment 10 100 24 120=2 := by norm_num [enrichment]

end BioProblems.Statements.BarcodeEnrichmentBias
