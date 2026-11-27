module

/-
The theorem statement is reproduced from Formal Conjectures, copyright 2026
The Formal Conjectures Authors, licensed under Apache-2.0.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Logic.Equiv.Defs

public section

/-- For every integer $n ≥ 2$, there is an ordering of $1, …, n$ such that every
pair of consecutive entries has prime sum. -/
theorem Erdos473.erdos_473.variants.finite :
    ∀ n : ℕ, 2 ≤ n → ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime := by
  sorry
