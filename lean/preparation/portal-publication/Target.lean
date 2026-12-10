import Mathlib

inductive Hardin229573Edge (n k : ℕ)
  | H (i : Fin n) (j : Fin (k - 1))
  | V (i : Fin (n - 1)) (j : Fin k)
  | D (i : Fin (n - 1)) (j : Fin (k - 1))
  | A (i : Fin (n - 1)) (j : Fin (k - 1))

def hardin229573Lo {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

def hardin229573Hi {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

def hardin229573First {n k : ℕ} : Hardin229573Edge n k → Fin n × Fin k
  | .H i j => (i, hardin229573Lo j)
  | .V i j => (hardin229573Lo i, j)
  | .D i j => (hardin229573Lo i, hardin229573Lo j)
  | .A i j => (hardin229573Lo i, hardin229573Hi j)

def hardin229573Second {n k : ℕ} : Hardin229573Edge n k → Fin n × Fin k
  | .H i j => (i, hardin229573Hi j)
  | .V i j => (hardin229573Hi i, j)
  | .D i j => (hardin229573Hi i, hardin229573Hi j)
  | .A i j => (hardin229573Hi i, hardin229573Lo j)

def hardin229573Mono {n k : ℕ} (f : Fin n × Fin k → Fin 4)
    (e : Hardin229573Edge n k) : Prop :=
  f (hardin229573First e) = f (hardin229573Second e)

def hardin229573OneDefect {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  ∃! e : Hardin229573Edge n k, hardin229573Mono f e

def hardin229573Normal {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  ∀ (i : Fin (n * k)) (b : Fin 4), b < f (finProdFinEquiv.symm i) →
    ∃ j : Fin (n * k), j < i ∧ f (finProdFinEquiv.symm j) = b

noncomputable def hardin229573Count (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n × Fin k → Fin 4 =>
    hardin229573OneDefect f ∧ hardin229573Normal f)).card

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 < n →
    (hardin229573Count n 3 : ℤ) =
      6 * (hardin229573Count (n - 1) 3 : ℤ) -
      13 * (hardin229573Count (n - 2) 3 : ℤ) +
      12 * (hardin229573Count (n - 3) 3 : ℤ) -
      4 * (hardin229573Count (n - 4) 3 : ℤ)
