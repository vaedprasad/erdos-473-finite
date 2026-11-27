module

/-
The theorem statement is reproduced from Formal Conjectures, copyright 2026
The Formal Conjectures Authors, licensed under Apache-2.0.
-/

public import Erdos473.Paths
public import Erdos473.Finite
public import Erdos473.Clusters
public import Erdos473.PrimeCount

public section

/-- For every integer $n ≥ 2$, there is an ordering of $1, …, n$ such that every
pair of consecutive entries has prime sum. -/
theorem Erdos473.erdos_473.variants.finite :
    ∀ n : ℕ, 2 ≤ n → ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime := by
  apply Erdos473MatchingInduction.finite_of_steps (C:=Erdos473TripleConstants.C) (B:=90953418231753380142)
    (by norm_num [Erdos473TripleConstants.C])
  · intro n k _ hn room thin
    exact Erdos473MatchingFiniteInduction.descend _ Erdos473SmallSeed.all
      Erdos473MatchingInduction.finite_expand Erdos473MatchingInduction.finite_three
      Erdos473MatchingInduction.finite_contract n k hn room thin
  · exact Erdos473LargeMatching.big_step Erdos473PackedCount.count
