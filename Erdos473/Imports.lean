module

public import Mathlib.Tactic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Basic

@[expose] public section

/-- The finite prime-sum permutation statement used by the descent. -/
abbrev Erdos473.FiniteStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime
