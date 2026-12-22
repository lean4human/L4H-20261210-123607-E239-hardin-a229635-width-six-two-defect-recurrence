-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5b.HardinA229635
import HardinA229635Split

open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5b

private theorem hardinA229635TailDefects_eq_upstream {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (r : Fin k → Fin q) (rs : List (Fin k → Fin q)) :
    hardinA229635TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => simp only [hardinA229635TailDefects, DefectTransfer.tailDefects]
  | cons t ts ih =>
      simp only [hardinA229635TailDefects, DefectTransfer.tailDefects,
        hardinA229635BondDefects, DefectTransfer.bondDefects, ih]

private theorem hardinA229635Defects_eq_upstream {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rs : List (Fin k → Fin q)) :
    hardinA229635Defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => simp only [hardinA229635Defects, DefectTransfer.defects]
  | cons r rs =>
      simp only [hardinA229635Defects, DefectTransfer.defects,
        hardinA229635BondDefects, DefectTransfer.bondDefects, hardinA229635TailDefects_eq_upstream]

private theorem hardinA229635Count_eq_upstream (n k : ℕ) :
    hardinA229635Count n k = HardinA229637RowColumn.T n k := by
  unfold hardinA229635Count HardinA229637RowColumn.T
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardinA229635Defects_eq_upstream,
    hardinA229635Horizontal, HardinA229637RowColumn.horiz,
    hardinA229635Between, HardinA229637RowColumn.betw,
    hardinA229635Canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  simpa only [hardinA229635Count_eq_upstream, hardinA229635Coefficients,
    HardinA229635Residual.coefficients] using HardinA229635Split.result n hn
