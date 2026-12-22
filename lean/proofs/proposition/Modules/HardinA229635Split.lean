import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5b.HardinA229635
import HardinA229532Split.Certificate

/-! The width-six two-defect recurrence from the split width-six certificate.

This restates `result` of the trureturing module `P5b.HardinA229635`
(1161e97e). The trureturing proof uses `HardinA229532Strip.finite_certificate`
in `HardinA229635State.closed` and in `HardinA229635Transfer.transition_counts`
and `terminal_correct`. Those proofs are repeated here with
`HardinA229532Split.Certificate.finite_certificate`, which has the same
statement. Every other step uses the trureturing declarations. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5b

namespace HardinA229635Split

open HardinA229584StripData (Row horizontal)
open WidthSix
open HardinA233177Canonical (Canonical canonical_exists_unique)
open HardinA229635State hiding closed
open HardinA229635Laws HardinA229635Starts
open HardinA229635Rows HardinA229635RowCertificate
open HardinA229635Transfer (T initial terminal initial_correct)
open HardinA229532Split.Certificate (finite_certificate)

private theorem inherited_valid_iff (p : Row) (d : ℕ) :
    HardinA229532StripData.Valid p d ↔ h p + d ≤ 1 := by
  change d ≤ 1 ∧ h p ≤ 1 - d ↔ h p + d ≤ 1
  omega

theorem closed (p r : Row) (d : ℕ) (hp : h p + d ≤ 1) (hr : cost p r ≤ d) :
    h r + (d - cost p r) ≤ 1 := by
  let budget : Fin 2 := ⟨d, by omega⟩
  exact (inherited_valid_iff r (d - cost p r)).mp
    (finite_certificate.2.1 p budget ((inherited_valid_iff p d).mpr hp) r hr)

private theorem inherited_valid (p : Row) (d : ℕ) (hp : h p + d ≤ 1) :
    HardinA229532StripData.Valid p d := by
  change d ≤ 1 ∧ h p ≤ 1 - d
  omega

private theorem old_cl (p : Row) (d : ℕ) (hpd : h p + d ≤ 1) :
    cl p d = (HardinA229532StripData.cl p d).castAdd 96 := by simp only [cl, ite_eq_left hpd]

private theorem old_counts (p : Row) (d : ℕ) (hp : h p + d ≤ 1) (s : State) :
    (∑ r : Row, if cost p r ≤ d ∧ cl r (d - cost p r) = s then (1 : ℤ) else 0) =
      T (cl p d) s := by
  rw [old_cl p d hp]
  refine Fin.addCases (m := 31) (n := 96) ?_ ?_ s
  · intro j
    rw [T, Fin.addCases_left, Fin.addCases_left]
    have he (r : Row) :
        (cost p r ≤ d ∧ cl r (d - cost p r) = j.castAdd 96) ↔
        (cost p r ≤ d ∧ HardinA229532StripData.cl r (d - cost p r) = j) := by
      by_cases hr : cost p r ≤ d
      · simp only [hr, true_and, old_cl _ _ (closed p r d hp hr)]
        exact (Fin.castAdd_injective 31 96).eq_iff
      · simp [hr]
    simp_rw [he]
    let budget : Fin 2 := ⟨d, by omega⟩
    exact finite_certificate.2.2.1 p budget (inherited_valid p d hp) j
  · intro j
    rw [T, Fin.addCases_left, Fin.addCases_right]
    have hzero (r : Row) : ¬ (cost p r ≤ d ∧ cl r (d - cost p r) = j.natAdd 31) := by
      rintro ⟨hr, hc⟩
      rw [old_cl _ _ (closed p r d hp hr)] at hc
      have hv := congrArg Fin.val hc
      have hl := (HardinA229532StripData.cl r (d - cost p r)).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp_rw [ite_eq_right (hzero _), Finset.sum_const_zero]

private theorem sum_relabel (p : Row) (d : ℕ) (s : State) (e : Equiv.Perm (Fin 3)) :
    (∑ r : Row, if cost (e ∘ p) r ≤ d ∧ cl r (d - cost (e ∘ p) r) = s
      then (1 : ℤ) else 0) =
    ∑ r : Row, if cost p r ≤ d ∧ cl r (d - cost p r) = s then (1 : ℤ) else 0 := by
  let E : Row ≃ Row := Equiv.piCongrRight fun _ : Fin 6 => e
  conv_lhs =>
    rw [← E.sum_comp]
  change (∑ r : Row, if cost (e ∘ p) (e ∘ r) ≤ d ∧
      cl (e ∘ r) (d - cost (e ∘ p) (e ∘ r)) = s then (1 : ℤ) else 0) = _
  simp only [cost_relabel, cl_relabel]

private theorem fresh_counts (p : Row) (d : ℕ) (hp : h p + d = 2) (hn : Canonical p)
    (s : State) :
    (∑ r : Row, if cost p r ≤ d ∧ cl r (d - cost p r) = s then (1 : ℤ) else 0) =
      T (cl p d) s := by
  have he := representatives_complete p hn (by omega)
  have hd : budget (fresh p) = d := by
    unfold budget
    rw [he]
    omega
  rw [cl, ite_eq_right (by omega), T, Fin.addCases_right, ← outgoing_count,
    ← checked_weights, he, hd]

theorem transition_counts (p : Row) (d : ℕ) (hp : Valid p d) (s : State) :
    (∑ r : Row, if cost p r ≤ d ∧ cl r (d - cost p r) = s then (1 : ℤ) else 0) =
      T (cl p d) s := by
  by_cases hold : h p + d ≤ 1
  · exact old_counts p d hold s
  · obtain ⟨q, ⟨hq, e, he⟩, _⟩ := canonical_exists_unique p
    unfold Valid at hp
    calc
      _ = ∑ r : Row, if cost q r ≤ d ∧ cl r (d - cost q r) = s then (1 : ℤ) else 0 := by
        rw [he, sum_relabel]
      _ = T (cl q d) s := fresh_counts q d (by rw [he, h_relabel]; omega) hq s
      _ = _ := by rw [he, cl_relabel]

theorem terminal_correct (p : Row) (d : ℕ) (hp : Valid p d) :
    terminal (cl p d) = if d = 0 then 1 else 0 := by
  by_cases hold : h p + d ≤ 1
  · rw [old_cl p d hold, terminal, Fin.addCases_left]
    let budget : Fin 2 := ⟨d, by omega⟩
    exact finite_certificate.1 p budget (inherited_valid p d hold)
  · obtain ⟨q, ⟨hq, e, he⟩, _⟩ := canonical_exists_unique p
    have hq' : h q + d = 2 := by unfold Valid at hp; rw [he, h_relabel]; omega
    have hr := representatives_complete q hq (by omega)
    have hd : budget (fresh q) = d := by unfold budget; rw [hr]; omega
    have hc : cl p d = cl q d := by rw [he, cl_relabel]
    rw [hc, cl, ite_eq_right (by omega), terminal, Fin.addCases_right, hd]

open DefectTransfer (lumped_count literalCount bondDefects)
open HardinA229635Residual
open HardinA229635Literal (six_labellings)

private theorem scalar_count (k : ℕ) :
    scalar T initial terminal k = 6 * (HardinA229637RowColumn.T (k + 1) 6 : ℤ) := by
  have labelled : (literalCount (q := 3) horizontal HardinA229532StripData.between 2 (k + 1) : ℤ) =
      scalar T initial terminal k :=
    lumped_count horizontal HardinA229532StripData.between id
      (bondDefects HardinA229532StripData.between) Valid cl T initial terminal 2
      (fun _ _ => rfl) terminal_correct legal transition_counts legal_start initial_correct k
  rw [← labelled, six_labellings]
  push_cast
  rfl

theorem result (n : ℕ) (hn : 31 ≤ n) :
    (HardinA229637RowColumn.T n 6 : ℤ) =
      ∑ j : Fin 27, coefficients j * (HardinA229637RowColumn.T (n - (j.val + 1)) 6 : ℤ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hzero := HardinA229635IntegerCertificate.residual_all_offsets t
  unfold HardinA229635Residual.residual at hzero
  have hlead : 30 + t + 1 = 31 + t := by omega
  have hlag (j : Fin 27) : 29 - j.val + t + 1 = 31 + t - (j.val + 1) := by omega
  simp only [scalar_count, hlead, hlag] at hzero
  simp_rw [mul_left_comm (coefficients _) 6, ← Finset.mul_sum] at hzero
  omega

end HardinA229635Split
