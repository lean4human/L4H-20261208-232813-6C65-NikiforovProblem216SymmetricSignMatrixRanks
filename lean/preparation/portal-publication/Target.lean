import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Computability.Partrec
import Mathlib.Algebra.Order.Star.Real

/-!
Vladimir Nikiforov, *Extrema of graph eigenvalues*, arXiv:1502.00359v1,
§2.4, Problem 2.16.

The source asks for a complete classification of the positive ranks `k` for
which the symmetric sign-matrix class `S_k` is nonempty.  The target records
that classification as a computable Boolean predicate on positive ranks.
-/

def nikiforovIsSignMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

def nikiforovInSk (k : ℕ) : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm ∧
    nikiforovIsSignMatrix A ∧
    A.rank = k ∧
    ∃ s : ℝ, 0 < s ∧ ∀ i : Fin n,
      let σ := Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)
      σ = 0 ∨ σ = s

/-- A complete effective answer to Problem 2.16. -/
def wishpool_target_prop : Prop :=
  ∃ classify : ℕ → Bool,
    Computable classify ∧
      ∀ k : ℕ, 0 < k → (classify k = true ↔ nikiforovInSk k)
