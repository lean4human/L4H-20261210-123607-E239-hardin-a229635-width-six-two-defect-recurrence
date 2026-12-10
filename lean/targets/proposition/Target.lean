import Mathlib

open scoped BigOperators

/-- Horizontal bonds within a row, recorded by their column indices. -/
def hardinA229635Horizontal (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun e => e.2.val = e.1.val + 1

/-- Diagonal and antidiagonal bonds, recorded by the upper and lower column indices. -/
def hardinA229635Between (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun e => e.2.val = e.1.val + 1 ∨ e.1.val = e.2.val + 1

def hardinA229635BondDefects {q k : ℕ} (edges : Finset (Fin k × Fin k))
    (upper lower : Fin k → Fin q) : ℕ :=
  (edges.filter fun e => upper e.1 = lower e.2).card

def hardinA229635TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | r, t :: ts => hardinA229635BondDefects V r t + hardinA229635BondDefects H t t +
      hardinA229635TailDefects H V t ts

def hardinA229635Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | r :: rs => hardinA229635BondDefects H r r + hardinA229635TailDefects H V r rs

/-- Each smaller colour must already occur before a cell of a given colour. -/
def hardinA229635Canonical {C : Type*} [LT C] {q : ℕ} (A : C → Fin q) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

instance hardinA229635ArrayCanonicalDecidable {n k : ℕ} :
    DecidablePred fun A : Fin n × Fin k → Fin 3 =>
      @hardinA229635Canonical (Fin n × Fin k)
        (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A :=
  fun _ => by unfold hardinA229635Canonical; infer_instance

/-- The count of row-major canonical arrays with exactly two monochromatic bonds. -/
def hardinA229635Count (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Fin n × Fin k → Fin 3 =>
    hardinA229635Defects (hardinA229635Horizontal k) (hardinA229635Between k)
      (List.ofFn fun i j => A (i, j)) = 2 ∧
    (@hardinA229635Canonical (Fin n × Fin k)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- Entry `j` is the coefficient of lag `j.val + 1`. -/
def hardinA229635Coefficients : Fin 27 → ℤ :=
  ![54, -1140, 11637, -54252, 33192, 658756, -1921212, -1566516, 12850374,
    -7108644, -35018232, 43506046, 38500440, -85687812, -200796, 75241308,
    -31685592, -25769200, 20878068, 213348, -3655770, 608916, 230904,
    -61761, -2790, 1800, -125]

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 31 ≤ n →
    (hardinA229635Count n 6 : ℤ) =
      ∑ j : Fin 27, hardinA229635Coefficients j *
        (hardinA229635Count (n - (j.val + 1)) 6 : ℤ)
