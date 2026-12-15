import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def degree {n : ℕ} (F : Family n) (x : Fin n) : ℕ :=
  (F.filter fun A => x ∈ A).card

def unionDeficitAtLeast {n : ℕ} (F : Family n) (r d : ℕ) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ i, A i ∈ F) →
    ((Finset.univ.biUnion A).card : ℕ) + d ≤ n

def braceDaykin {n : ℕ} (Z : Finset (Fin n)) : Family n :=
  (Finset.univ.powerset.filter fun A => (A ∩ Z).card ≤ 1)

def wishpool_target_prop : Prop :=
  ∀ n r : ℕ, 2 ≤ r → ∀ Z : Finset (Fin n), Z.card = r + 1 →
    let F := braceDaykin Z
    unionDeficitAtLeast F r 1 ∧ F.card = (r + 2) * 2 ^ (n - r - 1) ∧
      (∀ x : Fin n, 2 ^ (n - r - 1) ≤ degree F x) ∧
      (∀ x ∈ Z, degree F x = 2 ^ (n - r - 1))
