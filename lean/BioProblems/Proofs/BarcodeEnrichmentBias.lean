import BioProblems.Statements.BarcodeEnrichmentBias
open BioProblems.Statements.BarcodeEnrichmentBias

namespace BioProblems.Proofs.BarcodeEnrichmentBias

/- PMC10521976 · Barcode growth rates, frequency filter and biological replicates · https://pmc.ncbi.nlm.nih.gov/articles/PMC10521976/ -/
theorem solution_sign (a A b B T : ℝ) (ha : 0<a) (hA : 0<A) (hb : 0<b)
    (hB : 0<B) (hT : 0<T) :
    0<Real.log (enrichment a A b B)/T ↔ a*B<b*A := by
  rw [lt_div_iff₀ hT,zero_mul,← Real.log_one,Real.log_lt_log_iff (by norm_num)
    (show 0<enrichment a A b B by unfold enrichment; positivity)]
  unfold enrichment
  rw [lt_div_iff₀ (by positivity : 0<a/A),one_mul,div_lt_div_iff₀ hA hB]
theorem solution_scale (a A b B u : ℝ) (hu : 0<u) :
    enrichment a A (u*b) (u*B)=enrichment a A b B := by
  unfold enrichment
  rw [mul_div_mul_left _ _ hu.ne']

end BioProblems.Proofs.BarcodeEnrichmentBias
