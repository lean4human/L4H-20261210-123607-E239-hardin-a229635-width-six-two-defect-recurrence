-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5b.HardinA229635

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5b

private theorem hardinA229635Count_eq_upstream (n k : ℕ) :
    hardinA229635Count n k = HardinA229637RowColumn.T n k := by
  unfold hardinA229635Count HardinA229637RowColumn.T
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  simpa only [hardinA229635Count_eq_upstream, hardinA229635Coefficients,
    HardinA229635Residual.coefficients] using HardinA229635.result n hn
