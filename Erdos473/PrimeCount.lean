module

public import Erdos473.PrimeCount.ShellBounds
public import Erdos473.PrimeCount.Certificate

/-!
# A quantitative lower bound for primes in a short interval

`Erdos473PackedCount.count` shows that, for `N ≥ 90953418231753380142`, the interval
`(⌊33N/34⌋, N]` contains more than `0.0127 N / log N` primes. The proof combines the
prime estimates on quotient intervals with the finite floor-sum calculation.
-/

@[expose] public section

section

/- Transfer a summed integer credit certificate to the real shell budget. -/
namespace Erdos473CreditTransfer
open Finset Real
noncomputable section

lemma floor_eq (m : ℕ) : Erdos473Balanced.floorSum Erdos473RatioCoefficients.S Erdos473RatioCoefficients.b m = (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m:ℝ)/10000 := by
  unfold Erdos473Balanced.floorSum Erdos473FloorScan.total Erdos473RatioCoefficients.S
  rw [Int.cast_sum,Finset.sum_div]
  apply sum_congr rfl;intro j _
  simp only [Erdos473RatioCoefficients.b,Erdos473RatioCoefficients.D,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat]
  ring

lemma extend_eq (m : ℕ) : Erdos473OrdinaryCriterion.extend (Erdos473Balanced.floorSum Erdos473RatioCoefficients.S Erdos473RatioCoefficients.b) m =
    (Erdos473FloorScan.extend m (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m):ℝ)/10000 := by
  simp only [Erdos473OrdinaryCriterion.extend,Erdos473FloorScan.extend,Erdos473FloorScan.D,floor_eq,Int.cast_add,Int.cast_ite]
  split_ifs <;> push_cast <;> ring

lemma excess_le (m : ℕ) :
    Erdos473OrdinaryCriterion.excess (Erdos473Balanced.floorSum Erdos473RatioCoefficients.S Erdos473RatioCoefficients.b) m ≤
    (Erdos473FloorScan.row m (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m)
      (Erdos473FloorScan.extend (33*m/34) (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff (33*m/34)))
      (Erdos473FloorScan.extend ((33*(m+1)-1)/34) (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff ((33*(m+1)-1)/34))):ℝ)/10000 := by
  let x := Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m
  let y := Erdos473FloorScan.extend (33*m/34) (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff (33*m/34))
  let z := Erdos473FloorScan.extend ((33*(m+1)-1)/34) (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff ((33*(m+1)-1)/34))
  unfold Erdos473OrdinaryCriterion.excess
  rw [floor_eq,extend_eq,extend_eq]
  change max 0 ((x:ℝ)/10000-min ((y:ℝ)/10000) ((z:ℝ)/10000)) ≤ (((x-min y z).toNat:ℝ)/10000)
  apply max_le (by positivity)
  have e : (((x-min y z):ℤ):ℝ) ≤ ((x-min y z).toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  by_cases h : y≤z
  · rw [min_eq_left h] at e ⊢
    rw [min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))]
    push_cast at e
    linarith
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h'] at e ⊢
    rw [min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num))]
    push_cast at e
    linarith

lemma value_le_credit {m : ℕ} (mp : 0< m) :
    (Erdos473OrdinaryCriterion.excess (Erdos473Balanced.floorSum Erdos473RatioCoefficients.S Erdos473RatioCoefficients.b) m*((Erdos473OrdinaryShells.deci m:ℝ)/10))/(m*(m+1)) ≤
    (Erdos473FloorScan.point Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m:ℝ)/1000000000000 := by
  let a := Erdos473FloorScan.row m (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m)
      (Erdos473FloorScan.extend (33*m/34) (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff (33*m/34)))
      (Erdos473FloorScan.extend ((33*(m+1)-1)/34) (Erdos473FloorScan.total Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff ((33*(m+1)-1)/34)))
  change _ ≤ (Erdos473FloorScan.credit m a:ℝ)/1000000000000
  have el : Erdos473OrdinaryCriterion.excess (Erdos473Balanced.floorSum Erdos473RatioCoefficients.S Erdos473RatioCoefficients.b) m ≤ (a:ℝ)/10000 := excess_le m
  have dp : 0<10*m*(m+1) := by positivity
  have h := Nat.lt_mul_div_succ (a*Erdos473FloorScan.deci m*100000000) dp
  have bnd : (a:ℝ)*(Erdos473OrdinaryShells.deci m:ℝ)*100000000 ≤
      (Erdos473FloorScan.credit m a:ℝ)*(10*(m:ℝ)*(m+1)) := by
    have eq : Erdos473FloorScan.deci m=Erdos473OrdinaryShells.deci m := rfl
    rw [←eq]
    unfold Erdos473FloorScan.credit
    exact_mod_cast (by simpa [Nat.mul_comm] using h.le)
  have mp' : (0:ℝ)< m := by exact_mod_cast mp
  have v := mul_le_mul_of_nonneg_right el (show (0:ℝ)≤(Erdos473OrdinaryShells.deci m:ℝ)/10 by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem certified_budget (int_bound : ∑ m∈Icc 1 125000,Erdos473FloorScan.point Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m ≤ 12400000000) :
    ∑ m∈Icc 1 125000,(Erdos473OrdinaryCriterion.excess (Erdos473Balanced.floorSum Erdos473RatioCoefficients.S Erdos473RatioCoefficients.b) m*((Erdos473OrdinaryShells.deci m:ℝ)/10))/(m*(m+1)) ≤ 0.0124 := by
  calc
    _ ≤ ∑ m∈Icc 1 125000,(Erdos473FloorScan.point Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m:ℝ)/1000000000000 :=
      sum_le_sum fun m hm => value_le_credit (mem_Icc.mp hm).1
    _ ≤ _ := by
      rw [←sum_div,←Nat.cast_sum]
      have hh : (↑(∑ m∈Icc 1 125000,Erdos473FloorScan.point Erdos473RatioCoefficients.K Erdos473RatioCoefficients.coeff m):ℝ) ≤ 12400000000 := by exact_mod_cast int_bound
      linarith
end
end Erdos473CreditTransfer

end

section

/- Quantitative ordinary-prime density in the final thirty-fourth of every checked-range interval. -/
namespace Erdos473PackedCount

open Finset Real Chebyshev Erdos473RatioCoefficients

theorem mass {N : ℕ} (hn : 90953418231753380142 ≤ N) :
    0.0127*(N:ℝ)<theta N-theta (33*N/34:ℕ) := by
  apply Erdos473OrdinaryReduction.from_envelope hn (S:=S) (b:=b)
      (fun j hj => mem_Icc.mp hj) balance growth_ge height_le
      (fun _ hm => Erdos473OrdinaryShells.shell_bound hn hm)
  exact Erdos473CreditTransfer.certified_budget Erdos473PackedCredit.certified

theorem count (N : ℕ) (hn : 90953418231753380142 ≤ N) :
    0.0127*(N:ℝ)/log N < ((Ioc (33*N/34) N).filter Nat.Prime).card :=
  Erdos473OrdinaryReduction.count_from_mass (by omega) (mass hn)

end Erdos473PackedCount

end
