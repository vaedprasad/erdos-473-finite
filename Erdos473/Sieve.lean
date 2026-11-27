module

public import Erdos473.Imports

/-! Explicit logarithmic and Selberg sieve bounds used in the prime counts. -/

@[expose] public section

section

/- Explicit numerical bounds for prime-count intervals in the conductor construction. -/

namespace Erdos473LogBounds

open Real

lemma log_constant {c δ : ℝ} (k : ℕ) (hc : 0 < c) (hd : 0 ≤ δ)
    (h : c ≤ (2.718:ℝ)^k * (1+δ+δ^2/2+δ^3/6+δ^4/24)) :
    log c ≤ k+δ := by
  have e1 : (2.718:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have ek : exp (k:ℝ) = (exp 1)^k := by simp
  have er : 1+δ+δ^2/2+δ^3/6+δ^4/24 ≤ exp δ := by
    have hs := sum_le_exp_of_nonneg hd 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  apply (log_le_iff_le_exp hc).mpr
  rw [exp_add,ek]
  exact h.trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) e1 k) er (by positivity) (by positivity))

lemma log_log_bound {H : ℝ} (hH : 45 ≤ H) : log H ≤ 0.085*H := by
  have hc : log 45 ≤ (3:ℝ)+0.825 := log_constant 3 (by norm_num) (by norm_num) (by norm_num)
  have h := log_le_sub_one_of_pos (show 0 < H/45 by positivity)
  rw [log_div (by linarith) (by norm_num)] at h
  linarith

lemma endpoint_bounds {n x : ℝ} (hn : 0 < n) (hH : 45 ≤ log n)
    (hx : n-0.11*(n/log n) ≤ x ∧ x ≤ n+0.105*(n/log n)) :
    0 < x ∧ log n ≤ 1.001*log x ∧ log x ≤ 1.001*log n ∧
      x/log x ≤ 1.007*(n/log n) := by
  have hp : 0 < log n := by linarith
  have hL : n/log n ≤ n/45 := (div_le_div_iff₀ hp (by norm_num)).mpr (by nlinarith)
  have hl : 0.9975*n ≤ x := by linarith
  have hu : x ≤ 1.0025*n := by linarith
  have hxp : 0 < x := by linarith
  have h₁ := log_le_sub_one_of_pos (div_pos hxp hn)
  have h₂ := log_le_sub_one_of_pos (div_pos hn hxp)
  rw [log_div hxp.ne' hn.ne'] at h₁
  rw [log_div hn.ne' hxp.ne'] at h₂
  have q₁ : x/n ≤ 1.0025 := (div_le_iff₀ hn).mpr (by linarith)
  have q₂ : n/x ≤ 1.003 := (div_le_iff₀ hxp).mpr (by linarith)
  have hlx : log n ≤ 1.001*log x := by linarith
  refine ⟨hxp,hlx,by linarith,?_⟩
  have hlogx : 0 < log x := by linarith
  rw [div_le_iff₀ hlogx, mul_div_assoc', div_mul_eq_mul_div,
    le_div_iff₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hp.le, mul_nonneg hn.le (sub_nonneg.mpr hlx)]

lemma theta_errors {n x y : ℝ} (hn : 0 < n) (hH : 45 ≤ log n)
    (hx : n-0.11*(n/log n) ≤ x ∧ x ≤ n+0.105*(n/log n))
    (hy : n-0.11*(n/log n) ≤ y ∧ y ≤ n+0.105*(n/log n)) :
    (x/log x+y/log y)/840 < 0.0024*(n/log n) := by
  have ax := (endpoint_bounds hn hH hx).2.2.2
  have ay := (endpoint_bounds hn hH hy).2.2.2
  have : 0 < n/log n := div_pos hn (by linarith)
  linarith

lemma bt_fixed {n ℓ B C β : ℝ} (hn : 0 < n) (hH : 45 ≤ log n)
    (hℓ : 0 < ℓ) (hB : ℓ ≤ B) (hC : 0 < C) (hβ : 0 ≤ 1-0.085-β)
    (hb : log (B/C) ≤ (1-0.085-β)*45) :
    β*log n ≤ log (C*(n/log n)/ℓ) := by
  have hp : 0 < log n := by linarith
  have hBp : 0 < B := by linarith
  have hlog := log_le_log hℓ hB
  rw [log_div hBp.ne' hC.ne'] at hb
  rw [log_div (by positivity) hℓ.ne',log_mul hC.ne' (by positivity),
    log_div hn.ne' hp.ne']
  linarith [log_log_bound hH, mul_le_mul_of_nonneg_left hH hβ]

lemma bt_small {n ℓ : ℝ} (hn : 0 < n) (hH : 45 ≤ log n) (hℓ : 0 < ℓ) (hb : ℓ ≤ 97) :
    0.70*log n ≤ log (0.09*(n/log n)/(12*ℓ)) ∧
    0.75*log n ≤ log (0.11*(n/log n)/ℓ) := by
  constructor
  · rw [show 0.09*(n/log n)/(12*ℓ) = (0.09/12)*(n/log n)/ℓ by ring]
    exact bt_fixed hn hH hℓ hb (by norm_num) (by norm_num)
      ((log_constant (c := 97/(0.09/12)) (δ := 0.675) 9 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
  · exact bt_fixed hn hH hℓ hb (by norm_num) (by norm_num)
      ((log_constant (c := 97/0.11) (δ := 0.425) 7 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))

lemma bt_medium {n ℓ : ℝ} (hn : 0 < n) (hH : 45 ≤ log n) (hℓ : 0 < ℓ) (hb : ℓ ≤ 100000) :
    0.55*log n ≤ log (0.09*(n/log n)/(12*ℓ)) ∧
    0.60*log n ≤ log (0.11*(n/log n)/ℓ) := by
  constructor
  · rw [show 0.09*(n/log n)/(12*ℓ) = (0.09/12)*(n/log n)/ℓ by ring]
    exact bt_fixed hn hH hℓ hb (by norm_num) (by norm_num)
      ((log_constant (c := 100000/(0.09/12)) (δ := 0.425) 16 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
  · exact bt_fixed hn hH hℓ hb (by norm_num) (by norm_num)
      ((log_constant (c := 100000/0.11) (δ := 0.175) 14 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))

lemma bt_root_aux {n ℓ C β : ℝ} (hn : 0 < n) (hH : 45 ≤ log n)
    (hℓ : 0 < ℓ) (hb : ℓ ≤ sqrt n) (hC : 0 < C) (hβ : 0 ≤ 0.5-0.085-β)
    (hbound : log (1/C) ≤ (0.5-0.085-β)*45) :
    β*log n ≤ log (C*(n/log n)/ℓ) := by
  have hp : 0 < log n := by linarith
  have hlog := log_le_log hℓ hb
  rw [log_sqrt hn.le] at hlog
  rw [one_div,log_inv] at hbound
  rw [log_div (by positivity) hℓ.ne',log_mul hC.ne' (by positivity),log_div hn.ne' hp.ne']
  linarith [log_log_bound hH,mul_le_mul_of_nonneg_left hH hβ]

lemma bt_root {n ℓ : ℝ} (hn : 0 < n) (hH : 45 ≤ log n) (hℓ : 0 < ℓ) (hb : ℓ ≤ sqrt n) :
    0.30*log n ≤ log (0.09*(n/log n)/(12*ℓ)) ∧
    0.36*log n ≤ log (0.11*(n/log n)/ℓ) := by
  constructor
  · rw [show 0.09*(n/log n)/(12*ℓ) = (0.09/12)*(n/log n)/ℓ by ring]
    exact bt_root_aux hn hH hℓ hb (by norm_num) (by norm_num)
      ((log_constant (c := 1/(0.09/12)) (δ := 0.175) 5 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
  · exact bt_root_aux hn hH hℓ hb (by norm_num) (by norm_num)
      ((log_constant (c := 1/0.11) (δ := 0.475) 2 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))

lemma large_prime_error {n : ℝ} (hn : 0 < n) (hH : 45 ≤ log n) :
    log n / sqrt n + (log n)^2/(0.11*n) < 0.0001 := by
  have hp : 0 < log n := by linarith
  have hroot := sqrt_pos.mpr hn
  have hlog : log 100000 ≤ (12:ℝ)+0 := log_constant 12 (by norm_num) (by norm_num) (by norm_num)
  have gain : 100000*log n ≤ sqrt n := by
    apply (log_le_log_iff (by positivity) hroot).mp
    rw [log_mul (by norm_num) hp.ne',log_sqrt hn.le]
    linarith [log_log_bound hH]
  have q₁ : log n / sqrt n ≤ 0.00001 := (div_le_iff₀ hroot).mpr (by linarith)
  have sq := mul_self_le_mul_self (by positivity : 0 ≤ 100000*log n) gain
  have eq := sq_sqrt hn.le
  have q₂ : (log n)^2/(0.11*n) ≤ 0.00001 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith


/-- The earlier certificate range extends beyond the input scale of the
explicit logarithmic estimates. -/
theorem checked_range_log {n : ℝ} (hn : 90953418231753380142 ≤ n) : 45 ≤ log n := by
  apply (le_log_iff_exp_le (by linarith)).mpr
  have he : exp 45 = (exp 1)^45 := by
    simp
  rw [he]
  calc
    (exp 1)^45 ≤ (2.72:ℝ)^45 :=
      pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) 45
    _ ≤ 90953418231753380142 := by norm_num
    _ ≤ n := hn

end Erdos473LogBounds

end

section

/- Finite Selberg weights with an interval discrepancy of at most one. -/

namespace Erdos473Selberg

open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

/-- Mobius inversion on the multiples of a divisor in a squarefree number. -/
lemma mobius_multiples (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) =
    if l = m then (μ l : ℤ) else 0 := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on {n | Squarefree n}
    (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hmpos hm
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, zsmul_eq_mul]
      change μ (m/l) * μ l = μ m
      have hc : (m/l).Coprime l := Nat.coprime_of_squarefree_mul (by rwa [hmul])
      rw [← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, hmul]
    · intro d _ hdl
      rw [if_neg hdl.symm, smul_zero]
    · intro h
      exact (h (Nat.mem_divisors.mpr ⟨hl, by omega⟩)).elim
  · rw [if_neg hl, sum_eq_zero]
    intro d hd
    rw [if_neg, smul_zero]
    rintro rfl
    exact hl (Nat.dvd_of_mem_divisors hd)

lemma mobius_divisor_interval {P l m : ℕ} (hs : Squarefree P) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have h := mobius_multiples l m (hs.squarefree_of_dvd hm)
  have he : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0) =
      ∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0 := by
    rw [← Nat.divisors_filter_dvd_of_dvd hs.ne_zero hm, Finset.sum_filter]
    congr! 1 with d
    by_cases h₁ : l ∣ d <;> by_cases h₂ : d ∣ m <;> simp [h₁,h₂]
  exact_mod_cast he.trans h

/-- The sum of squares weight on all divisors of a squarefree sieve support has
total absolute mass at most the square of the l1 norm of the coefficients. -/
theorem lambda_error_le (s : BoundingSieve) (w : ℕ → ℝ)
    (hr : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1) :
    s.errSum (lambdaSquared w) ≤ (∑ d ∈ s.prodPrimes.divisors, |w d|)^2 := by
  let P := s.prodPrimes
  have triangle (d : ℕ) : |lambdaSquared w d| ≤ lambdaSquared (fun t => |w t|) d := by
    unfold lambdaSquared
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    split_ifs <;> simp [abs_mul]
  calc s.errSum (lambdaSquared w)
      ≤ ∑ d ∈ P.divisors, lambdaSquared (fun t => |w t|) d := by
          apply sum_le_sum
          intro d hd
          exact (mul_le_of_le_one_right (abs_nonneg _) (hr d hd)).trans (triangle d)
    _ = ∑ d ∈ P.divisors, ∑ i ∈ P.divisors, ∑ j ∈ P.divisors,
          if d = Nat.lcm i j then |w i| * |w j| else 0 := by
          unfold lambdaSquared
          congr! 1 with d hd
          rw [Nat.mem_divisors] at hd
          have h (i j : ℕ) : (i ∣ d ∧ j ∣ d ∧ d = i.lcm j) = (d = i.lcm j) := by
            simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
          simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ite_sum_zero,
            ← ite_and, h]
    _ = (∑ d ∈ P.divisors, |w d|)^2 := by
          rw [sq, sum_mul, sum_comm]
          congr! 1 with i hi
          rw [mul_sum, sum_comm]
          congr! 1 with j hj
          rw [sum_ite_eq_of_mem']
          exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hi)
            (Nat.dvd_of_mem_divisors hj), s.prodPrimes_ne_zero⟩

/-- The truncated Selberg mass and the numerator of the optimal weights. -/
noncomputable def truncMass (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ k ∈ s.prodPrimes.divisors, if d ∣ k ∧ k ≤ z then s.selbergTerms k else 0

noncomputable def sieveWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  (μ d : ℝ) * truncMass s z d / (s.nu d * truncMass s z 1)

lemma truncMass_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : 0 < truncMass s z 1 := by
  unfold truncMass
  apply Finset.sum_pos'
  · intro k hk
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hk)).le
    · rfl
  · refine ⟨1, Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, ?_⟩
    rw [if_pos ⟨dvd_refl 1,hz⟩]
    exact s.selbergTerms_pos (one_dvd _)

lemma sieveWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : sieveWeight s z 1 = 1 := by
  simp [sieveWeight, s.nu_mult.map_one, (truncMass_pos s hz).ne']

lemma diagonal_optimal (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (l : ℕ)
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * sieveWeight s z d else 0) =
      (if l ≤ z then s.selbergTerms l * (μ l : ℝ) else 0) / truncMass s z 1 := by
  let P := s.prodPrimes
  have pos := truncMass_pos s hz
  have swap (d : ℕ) (hd : d ∈ P.divisors) :
      s.nu d * sieveWeight s z d =
       ((μ d : ℝ) * truncMass s z d) / truncMass s z 1 := by
    unfold sieveWeight
    field_simp [s.nu_ne_zero (Nat.dvd_of_mem_divisors hd)]
  calc _ = (∑ d ∈ P.divisors, ∑ k ∈ P.divisors,
        if l ∣ d ∧ d ∣ k ∧ k ≤ z then (μ d : ℝ) * s.selbergTerms k else 0) / truncMass s z 1 := by
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro d hd
          rw [swap d hd, truncMass, mul_sum]
          by_cases h : l ∣ d
          · simp only [h,true_and,if_true,mul_ite,mul_zero,P]
          · simp [h]
    _ = (∑ k ∈ P.divisors, if k ≤ z then
         (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) * s.selbergTerms k
         else 0) / truncMass s z 1 := by
          rw [Finset.sum_comm]
          congr! 1
          apply sum_congr rfl
          intro k hk
          by_cases h : k ≤ z
          · simp only [h, and_true, if_true, Finset.sum_mul, ite_mul, zero_mul]
          · simp [h]
    _ = _ := by
          congr 1
          rw [Finset.sum_eq_single l]
          · rw [mobius_divisor_interval s.prodPrimes_squarefree (Nat.dvd_of_mem_divisors hl)]
            simp [mul_comm]
          · intro k hk hkl
            rw [mobius_divisor_interval s.prodPrimes_squarefree (Nat.dvd_of_mem_divisors hk)]
            simp [hkl.symm]
          · exact fun hn => (hn hl).elim

theorem optimal_main (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (sieveWeight s z)) = (truncMass s z 1)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  let G := truncMass s z 1
  have hG : 0 < G := truncMass_pos s hz
  calc _ = (∑ l ∈ s.prodPrimes.divisors, if 1 ∣ l ∧ l ≤ z then s.selbergTerms l else 0) / G^2 := by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro l hl
        rw [diagonal_optimal s hz l hl]
        by_cases h : l ≤ z
        · simp only [h, if_true, one_dvd, and_self]
          have hsq : (μ l : ℝ)^2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
              (s.squarefree_of_mem_divisors_prodPrimes hl)
          have hg := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
          change (s.selbergTerms l)⁻¹ * ((s.selbergTerms l * (μ l : ℝ))/G)^2 = _
          rw [div_pow,mul_pow,hsq]
          field_simp
        · simp [h]
    _ = _ := by
      change G / G^2 = G⁻¹
      field_simp

lemma divisor_lcm_recover {d k e : ℕ} (hk : Squarefree k) (hd : d ∣ k) (he : e ∣ d) :
    Nat.lcm d (k/e) = k := by
  have hek := he.trans hd
  have heq := Nat.div_mul_cancel hek
  have hcop : (k/e).Coprime e := Nat.coprime_of_squarefree_mul (by rwa [heq])
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd hd (Nat.div_dvd_of_dvd hek)
  · have hm : k/e * e ∣ d.lcm (k/e) :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right ..) (he.trans (Nat.dvd_lcm_left ..))
    rwa [heq] at hm

/-- Removing a divisor of d from each multiple of d gives distinct divisors,
and their Selberg terms majorize the weight numerator. -/
theorem truncMass_bound (s : BoundingSieve) (z d : ℕ) (hd : d ∣ s.prodPrimes) :
    (s.nu d)⁻¹ * truncMass s z d ≤ truncMass s z 1 := by
  let P := s.prodPrimes
  let M := P.divisors.filter (fun k => d ∣ k ∧ k ≤ z)
  let D := P.divisors.filter (fun k => k ≤ z)
  let f (t : ℕ × ℕ) := t.1 / t.2
  have hm (k : ℕ) (h : k ∈ M) : k ∣ P ∧ d ∣ k ∧ k ≤ z :=
    ⟨Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
  have input (v : ℕ × ℕ) (hv : v ∈ M ×ˢ d.divisors) :
      v.1 ∣ P ∧ d ∣ v.1 ∧ v.1 ≤ z ∧ v.2 ∣ d := by
    obtain ⟨hk, he⟩ := Finset.mem_product.mp hv
    exact ⟨(hm _ hk).1,(hm _ hk).2.1,(hm _ hk).2.2,Nat.dvd_of_mem_divisors he⟩
  have recover (v : ℕ × ℕ) (hv : v ∈ M ×ˢ d.divisors) :
      d.lcm (f v) = v.1 := by
    obtain ⟨hk, hdk, _, he⟩ := input v hv
    exact divisor_lcm_recover (s.squarefree_of_dvd_prodPrimes hk) hdk he
  have inj : Set.InjOn f ↑(M ×ˢ d.divisors) := by
    intro v hv w hw h
    have hk : v.1 = w.1 := (recover v hv).symm.trans ((congrArg (Nat.lcm d) h).trans (recover w hw))
    obtain ⟨hkv, hdv, _, hev⟩ := input v hv
    obtain ⟨hkw, hdw, _, hew⟩ := input w hw
    have h₁ : f v * v.2 = v.1 := Nat.div_mul_cancel (hev.trans hdv)
    have h₂ : f w * w.2 = w.1 := Nat.div_mul_cancel (hew.trans hdw)
    have hy : f w ≠ 0 := by
      intro z
      rw [z, zero_mul] at h₂
      exact (s.squarefree_of_dvd_prodPrimes hkw).ne_zero h₂.symm
    rw [h] at h₁
    exact Prod.ext hk (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hy) (h₁.trans (hk.trans h₂.symm)))
  have sub : (M ×ˢ d.divisors).image f ⊆ D := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hk, hdk, hz, he⟩ := input v hv
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.div_dvd_of_dvd (he.trans hdk)).trans hk,s.prodPrimes_ne_zero⟩,
      (Nat.div_le_self ..).trans hz⟩
  have terms (k : ℕ) (hk : k ∈ M) (e : ℕ) (he : e ∈ d.divisors) :
      (s.selbergTerms e)⁻¹ * s.selbergTerms k = s.selbergTerms (k/e) := by
    have hek := (Nat.dvd_of_mem_divisors he).trans (hm k hk).2.1
    have hmk := Nat.div_mul_cancel hek
    have hc : (k/e).Coprime e := Nat.coprime_of_squarefree_mul (by
      rw [hmk]
      exact s.squarefree_of_dvd_prodPrimes (hm k hk).1)
    have eq := s.selbergTerms_isMultiplicative.map_mul_of_coprime hc
    rw [hmk] at eq
    calc _ = (s.selbergTerms e)⁻¹ * (s.selbergTerms (k/e) * s.selbergTerms e) := congrArg _ eq
         _ = _ := by
           have gne := (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors he).trans hd)).ne'
           field_simp
  calc _ = (∑ e ∈ d.divisors, (s.selbergTerms e)⁻¹) * ∑ k ∈ M, s.selbergTerms k := by
          rw [s.nu_inv_eq_sum_divisors_inv_selbergTerms hd, ← Finset.sum_filter,
            Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd, truncMass, ← Finset.sum_filter]
    _ = ∑ v ∈ M ×ˢ d.divisors, s.selbergTerms (f v) := by
          rw [Finset.sum_mul, Finset.sum_product, Finset.sum_comm]
          apply sum_congr rfl
          intro e he
          rw [Finset.mul_sum]
          exact sum_congr rfl fun k hk => terms k hk e he
    _ = ∑ j ∈ (M ×ˢ d.divisors).image f, s.selbergTerms j := (Finset.sum_image inj).symm
    _ ≤ ∑ j ∈ D, s.selbergTerms j :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun j hj _ =>
            (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hj).1)).le
    _ = _ := by simp [D, truncMass, Finset.sum_filter, P]

theorem sieveWeight_abs_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (d : ℕ)
    (hd : d ∣ s.prodPrimes) : |sieveWeight s z d| ≤ 1 := by
  have den := s.nu_pos_of_dvd_prodPrimes hd
  have G := truncMass_pos s hz
  have num : 0 ≤ truncMass s z d := by
    apply sum_nonneg
    intro k hk
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hk)).le
    · rfl
  have mu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [sieveWeight, abs_div, abs_mul, mu, one_mul, abs_of_nonneg num,
    abs_of_pos (mul_pos den G), div_le_one (mul_pos den G)]
  have h := truncMass_bound s z d hd
  rwa [← div_eq_inv_mul, div_le_iff₀ den, mul_comm] at h

lemma sieveWeight_vanish (s : BoundingSieve) {z d : ℕ} (hz : z < d) : sieveWeight s z d = 0 := by
  have num : truncMass s z d = 0 := by
    unfold truncMass
    apply sum_eq_zero
    intro k hk
    apply if_neg
    rintro ⟨hdk, hkz⟩
    exact hz.not_ge ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hk) hdk).trans hkz)
  simp [sieveWeight, num]

theorem optimal_sieve (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hr : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1) :
    s.siftedSum ≤ s.totalMass / truncMass s z 1 + (z : ℝ)^2 := by
  let F := s.prodPrimes.divisors.filter (· ≤ z)
  have sub : F ⊆ Finset.Icc 1 z := by
    intro d hd
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,k⟩
  have card : F.card ≤ z := by simpa using Finset.card_le_card sub
  have bound : (∑ d ∈ s.prodPrimes.divisors, |sieveWeight s z d|) ≤ z := by
    calc _ = ∑ d ∈ F, |sieveWeight s z d| := by
                rw [Finset.sum_subset (Finset.filter_subset _ _)]
                intro d hd hn
                rw [sieveWeight_vanish s (by simpa [F,hd] using hn),abs_zero]
         _ ≤ ∑ d ∈ F, (1 : ℝ) := sum_le_sum fun d hd =>
                sieveWeight_abs_le s hz d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
         _ = (F.card : ℝ) := by simp
         _ ≤ _ := by exact_mod_cast card
  calc _ ≤ s.totalMass * s.mainSum (lambdaSquared (sieveWeight s z)) + s.errSum (lambdaSquared (sieveWeight s z)) :=
          s.siftedSum_le_mainSum_errSum_of_upperMoebius _ (upperMoebius_lambdaSquared _ (sieveWeight_one s hz))
       _ ≤ _ := by
          rw [optimal_main s hz, ←div_eq_mul_inv]
          apply add_le_add_right
          exact (lambda_error_le s _ hr).trans (by gcongr)


end Erdos473Selberg

end

section

namespace Erdos473Progressions

/-- The count in a single progression on a real interval differs from its length
divided by the modulus by strictly less than one. -/
theorem discrepancy {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {q : ℕ} (hq : 0 < q) (v : ℕ) :
    |((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n v)).card -
      (y-x)/(q : ℝ)| < 1 := by
  let Q := (q : ℝ)
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have floor_eq (z : ℝ) (hz : 0 ≤ z) :
      ⌊((⌊z⌋₊ : ℚ)-v)/(q : ℚ)⌋ = ⌊(z-v)/Q⌋ := by
    dsimp [Q]
    simp only [Int.floor_div_natCast,Int.floor_sub_natCast,Int.floor_natCast,
      Int.natCast_floor_eq_floor hz]
  have dc := Nat.Ioc_filter_modEq_card ⌊x⌋₊ ⌊y⌋₊ hq v
  rw [floor_eq y (hx.trans hxy),floor_eq x hx] at dc
  have mono : ⌊(x-v)/Q⌋ ≤ ⌊(y-v)/Q⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hQ.le)
  rw [max_eq_left (sub_nonneg.mpr mono)] at dc
  have eqreal : (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n v)).card : ℝ) =
      (⌊(y-v)/Q⌋ : ℝ) - (⌊(x-v)/Q⌋ : ℝ) := by exact_mod_cast dc
  rw [eqreal,abs_lt]
  have diff : (y-x)/(q : ℝ) = (y-v)/Q-(x-v)/Q := by dsimp [Q]; ring
  rw [diff]
  constructor <;> linarith [Int.floor_le ((x-v)/Q),Int.lt_floor_add_one ((x-v)/Q),
    Int.floor_le ((y-v)/Q),Int.lt_floor_add_one ((y-v)/Q)]

theorem crt_discrepancy {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hc : q.Coprime d) (c : ℕ) :
    |((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n c ∧ d ∣ n)).card -
      (y-x)/((q*d : ℕ) : ℝ)| < 1 := by
  let v := Nat.chineseRemainder hc c 0
  have hf : ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n c ∧ d ∣ n)) =
      (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq (q*d) n v.val) := by
    apply Finset.filter_congr
    intro n _
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,← Nat.modEq_zero_iff_dvd]
    exact and_congr ⟨(·.trans v.prop.1.symm),(·.trans v.prop.1)⟩
      ⟨(·.trans v.prop.2.symm),(·.trans v.prop.2)⟩
  rw [hf]
  exact discrepancy hx hxy (Nat.mul_pos hq hd) _

end Erdos473Progressions

end

section

namespace Erdos473Selberg

open Finset Nat BoundingSieve

def sievePrimes (z q : ℕ) : Finset ℕ := (Nat.primesLE z).filter (fun p => ¬p ∣ q)

def sieveProduct (z q : ℕ) : ℕ := ∏ p ∈ sievePrimes z q, p

lemma mem_sievePrimes {z q p : ℕ} : p ∈ sievePrimes z q ↔ p.Prime ∧ p ≤ z ∧ ¬p ∣ q := by
  simp [sievePrimes, Nat.mem_primesLE, and_assoc, _root_.and_comm]

lemma sieveProduct_sqfree (z q : ℕ) : Squarefree (sieveProduct z q) := by
  apply (squarefree_primorial z).squarefree_of_dvd
  rw [sieveProduct, primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma sieveProduct_primes (z q : ℕ) : (sieveProduct z q).primeFactors = sievePrimes z q :=
  Nat.primeFactors_prod fun _ h => (mem_sievePrimes.mp h).1

lemma sieveProduct_coprime (z q : ℕ) : (sieveProduct z q).Coprime q := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p h
  obtain ⟨hp,_,hq⟩ := mem_sievePrimes.mp h
  exact hp.coprime_iff_not_dvd.mpr hq

lemma sieveProduct_divides_iff {z q d : ℕ} (hd : d ≤ z) :
    d ∣ sieveProduct z q ↔ Squarefree d ∧ d.Coprime q := by
  constructor
  · exact fun h => ⟨(sieveProduct_sqfree z q).squarefree_of_dvd h,
      (sieveProduct_coprime z q).of_dvd_left h⟩
  · rintro ⟨hs,hc⟩
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff (sieveProduct_sqfree z q).ne_zero,
      sieveProduct_primes]
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact mem_sievePrimes.mpr ⟨hp',(Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hpd).trans hd,
      hp'.coprime_iff_not_dvd.mp (hc.of_dvd_left hpd)⟩

noncomputable def intervalSieve (x y : ℝ) (q c z : ℕ) : BoundingSieve where
  support := (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n c)
  prodPrimes := sieveProduct z q
  prodPrimes_squarefree := sieveProduct_sqfree z q
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (y-x)/q
  nu := ⟨fun d => (d : ℝ)⁻¹, by simp⟩
  nu_mult := ⟨by simp, fun _ => by simp [mul_comm]⟩
  nu_pos_of_prime := fun p hp _ => by
    change 0 < (p : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    change (p : ℝ)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma intervalTerms (x y : ℝ) (q c z d : ℕ) :
    (intervalSieve x y q c z).selbergTerms d = (d.totient : ℝ)⁻¹ := by
  have h : (d.totient : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have e := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    simpa using e
  rw [selbergTerms_apply,h,mul_inv,Finset.prod_inv_distrib]
  rfl

noncomputable def divisorMass (q z : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime q), (d.totient : ℝ)⁻¹

lemma intervalMass (x y : ℝ) (q c z : ℕ) :
    truncMass (intervalSieve x y q c z) z 1 = divisorMass q z := by
  unfold truncMass divisorMass
  simp only [one_dvd,true_and,← Finset.sum_filter,intervalTerms]
  congr 1
  ext d
  change (d ∈ (sieveProduct z q).divisors.filter (· ≤ z)) ↔ _
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors,
    (sieveProduct_sqfree z q).ne_zero,ne_eq,not_false_eq_true,and_true]
  constructor
  · rintro ⟨h,dz⟩
    have h' := (sieveProduct_divides_iff dz).mp h
    exact ⟨⟨Nat.pos_of_ne_zero h'.1.ne_zero,dz⟩,h'⟩
  · rintro ⟨⟨_,dz⟩,hs⟩
    exact ⟨(sieveProduct_divides_iff dz).mpr hs,dz⟩

theorem progression_sieve {x y : ℝ} {q z : ℕ} (c : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hzx : (z : ℝ) ≤ x) (hq : 0 < q) (hz : 1 ≤ z) :
    (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => Nat.ModEq q p c ∧ p.Prime)).card : ℝ)
      ≤ ((y-x)/q) / divisorMass q z + (z:ℝ)^2 := by
  let s := intervalSieve x y q c z
  have err (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) : |s.rem d| ≤ 1 := by
    have hdiv : d ∣ sieveProduct z q := Nat.dvd_of_mem_divisors hd
    have hc := ((sieveProduct_coprime z q).of_dvd_left hdiv).symm
    have ht := (Erdos473Progressions.crt_discrepancy hx hxy hq (Nat.pos_of_mem_divisors hd) hc c).le
    have m : s.multSum d = (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n c ∧ d ∣ n)).card : ℝ) := by
      simp [s, intervalSieve, multSum, Finset.filter_filter]
    rw [rem,m]
    change abs (_ - (d : ℝ)⁻¹ * ((y-x)/q)) ≤ 1
    have eq' : (d : ℝ)⁻¹ * ((y-x)/q) = (y-x)/((q*d:ℕ):ℝ) := by push_cast; ring
    rwa [eq']
  have count :
      (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => Nat.ModEq q p c ∧ p.Prime)).card : ℝ) ≤ s.siftedSum := by
    have sub : ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => Nat.ModEq q p c ∧ p.Prime)) ⊆
      s.support.filter (fun p => s.prodPrimes.Coprime p) := by
      intro p hp
      obtain ⟨hpI, hc, hPrime⟩ := Finset.mem_filter.mp hp
      have xp : x < p := (Nat.floor_lt hx).mp (Finset.mem_Ioc.mp hpI).1
      have zp : z < p := by exact_mod_cast hzx.trans_lt xp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpI,hc⟩, ?_⟩
      apply Nat.Coprime.symm
      apply hPrime.coprime_iff_not_dvd.mpr
      intro hpP
      have hx' := Nat.mem_primeFactors.mpr ⟨hPrime,hpP,s.prodPrimes_ne_zero⟩
      change p ∈ (sieveProduct z q).primeFactors at hx'
      rw [sieveProduct_primes] at hx'
      exact zp.not_ge (mem_sievePrimes.mp hx').2.1
    have hs : s.siftedSum = ((s.support.filter (fun p => s.prodPrimes.Coprime p)).card : ℝ) := by
      simp [siftedSum, s, intervalSieve]
    rw [hs]
    exact_mod_cast Finset.card_le_card sub
  have upper := count.trans (optimal_sieve s hz err)
  rw [← intervalMass x y q c z]
  exact upper

end Erdos473Selberg

end

section

namespace Erdos473Selberg

open Finset Nat

noncomputable def reciprocalHom : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

/-- A finite sum of reciprocals of positive integers supported on the primes of k. -/
lemma sum_reciprocals_smooth {k : ℕ} (hk : k ≠ 0) (A : Finset ℕ)
    (hA : ∀ m ∈ A, m ∈ Nat.factoredNumbers k.primeFactors) :
    (∑ m ∈ A, (m : ℝ)⁻¹) ≤ (k : ℝ)/k.totient := by
  have hprime {p : ℕ} (hp : p.Prime) : ‖reciprocalHom p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have ev := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f:=reciprocalHom) hprime k.primeFactors).2
  let E := Nat.factoredNumbers k.primeFactors
  let f : {m // m ∈ A} → E := fun m => ⟨m.val,hA m.val m.prop⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun v : E => v.val) h)
  have hsum : (∑ m ∈ A, (m:ℝ)⁻¹) = ∑ m ∈ A.attach.image f, reciprocalHom m.val := by
    rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
    exact (Finset.sum_attach _ _).symm
  rw [hsum]
  apply (ev.summable.sum_le_tsum _ (fun _ _ => by change 0 ≤ (_:ℝ)⁻¹; positivity)).trans
  rw [ev.tsum_eq]
  have hf : k.primeFactors.filter Nat.Prime = k.primeFactors :=
    Finset.filter_eq_self.mpr fun _ h => Nat.prime_of_mem_primeFactors h
  rw [hf]
  change ∏ p ∈ k.primeFactors, (1 - (p:ℝ)⁻¹)⁻¹ ≤ _
  rw [Finset.prod_inv_distrib]
  have ht : (k.totient : ℝ) = k * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors k)
  rw [ht]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [div_mul_eq_div_div,div_self hk',one_div]

theorem harmonic_le_divisorMass {q z : ℕ} (hq : 0 < q) :
    (harmonic z : ℝ) ≤ (q : ℝ)/q.totient * divisorMass q z := by
  classical
  let I := Finset.Icc 1 z
  let P := sieveProduct z q
  let D := I.filter (fun d => Squarefree d ∧ d.Coprime q)
  let F (n : ℕ) := n.gcd P
  have npos {n : ℕ} (hn : n ∈ I) : 0 < n := (Finset.mem_Icc.mp hn).1
  have dm {n : ℕ} (hn : n ∈ I) : F n ∈ D := by
    have hd := Nat.gcd_dvd_right n P
    have hp : 0 < F n := Nat.gcd_pos_of_pos_left _ (npos hn)
    have hz : F n ≤ z := (Nat.le_of_dvd (npos hn) (Nat.gcd_dvd_left n P)).trans (Finset.mem_Icc.mp hn).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,hz⟩,(sieveProduct_divides_iff hz).mp hd⟩
  have fiber (d : ℕ) (hd : d ∈ D) :
      (∑ n ∈ I with F n = d, (n:ℝ)⁻¹) ≤ (q:ℝ)/q.totient * (d.totient:ℝ)⁻¹ := by
    let T := I.filter (fun n => F n = d)
    let f (n : ℕ) := n/d
    have info (n : ℕ) (hn : n ∈ T) : n ∈ I ∧ F n = d := Finset.mem_filter.mp hn
    have fac (n : ℕ) (hn : n ∈ T) : f n * d = n := by
      obtain ⟨_,hh⟩ := info n hn
      exact Nat.div_mul_cancel (hh ▸ Nat.gcd_dvd_left n P)
    have inj : Set.InjOn f ↑T := by
      intro n hn m hm h
      exact (fac n hn).symm.trans ((congrArg (· * d) h).trans (fac m hm))
    have smooth (m : ℕ) (hm : m ∈ T.image f) : m ∈ Nat.factoredNumbers (q*d).primeFactors := by
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
      have hnI := (info n hn).1
      have hd0 := (Finset.mem_filter.mp hd).2.1.ne_zero
      have hmq : q*d ≠ 0 := Nat.mul_ne_zero hq.ne' hd0
      have hfd : f n ∣ n := ⟨d,(fac n hn).symm⟩
      refine Nat.mem_factoredNumbers_of_primeFactors_subset ?_ ?_
      · exact ne_zero_of_dvd_ne_zero (npos hnI).ne' hfd
      · intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpn := (Nat.dvd_of_mem_primeFactors hp).trans hfd
        apply Nat.mem_primeFactors.mpr
        refine ⟨hpr,?_,hmq⟩
        by_cases hpq : p ∣ q
        · exact dvd_mul_of_dvd_left hpq _
        · have hpz : p ≤ z := (Nat.le_of_dvd (npos hnI) hpn).trans (Finset.mem_Icc.mp hnI).2
          have hpp : p ∈ P.primeFactors := by
            rw [show P = sieveProduct z q from rfl,sieveProduct_primes]
            exact mem_sievePrimes.mpr ⟨hpr,hpz,hpq⟩
          have hpd : p ∣ d := (info n hn).2 ▸ Nat.dvd_gcd hpn (Nat.dvd_of_mem_primeFactors hpp)
          exact dvd_mul_of_dvd_right hpd _
    have hd0 := (Finset.mem_filter.mp hd).2.1.ne_zero
    have dto := (Finset.mem_filter.mp hd).2.2
    have ht := sum_reciprocals_smooth (Nat.mul_ne_zero hq.ne' hd0) (T.image f) smooth
    calc _ = (d : ℝ)⁻¹ * ∑ m ∈ T.image f, (m:ℝ)⁻¹ := by
                rw [Finset.mul_sum, Finset.sum_image inj]
                apply Finset.sum_congr rfl
                intro n hn
                nth_rw 1 [←fac n hn]
                simp
         _ ≤ (d : ℝ)⁻¹ * ((q*d : ℕ):ℝ)/(q*d).totient := by
                rw [mul_div_assoc]
                exact mul_le_mul_of_nonneg_left ht (by positivity)
         _ = _ := by
                rw [Nat.totient_mul dto.symm,Nat.cast_mul,Nat.cast_mul]
                have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd0
                field_simp
  calc (harmonic z : ℝ) = ∑ n ∈ I, (n:ℝ)⁻¹ := by simp [I,harmonic_eq_sum_Icc]
       _ = ∑ d ∈ D, ∑ n ∈ I with F n = d, (n:ℝ)⁻¹ :=
              (Finset.sum_fiberwise_of_maps_to (fun _ hn => dm hn) _).symm
       _ ≤ ∑ d ∈ D, (q:ℝ)/q.totient * (d.totient:ℝ)⁻¹ := Finset.sum_le_sum fiber
       _ = _ := by rw [← Finset.mul_sum]; rfl

theorem log_le_divisorMass {q : ℕ} (hq : 0 < q) (z : ℕ) :
    Real.log (z+1 : ℕ) ≤ (q:ℝ)/q.totient * divisorMass q z :=
  (log_add_one_le_harmonic z).trans (harmonic_le_divisorMass hq)

/-- An upper bound for primes in one residue class in an interval, with an arbitrary
real sieve cutoff between one and the left endpoint. -/
theorem interval_prime_upper {x y t : ℝ} {q : ℕ} (c : ℕ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (htx : t ≤ x) (hq : 0 < q) (ht : 1 < t) :
    (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => Nat.ModEq q p c ∧ p.Prime)).card : ℝ)
      ≤ (y-x) / ((q.totient : ℝ) * Real.log t) + t^2 := by
  let z := ⌊t⌋₊
  have hz : 1 ≤ z := Nat.le_floor (by simpa using ht.le)
  have hzt : (z : ℝ) ≤ t := Nat.floor_le (by linarith)
  have H := progression_sieve c hx hxy (hzt.trans htx) hq hz
  apply H.trans
  apply _root_.add_le_add
  · have htq : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hlog : 0 < Real.log t := Real.log_pos ht
    have hl : Real.log t ≤ (q:ℝ)/q.totient * divisorMass q z := by
      apply le_trans _ (log_le_divisorMass hq z)
      apply Real.log_le_log (by linarith)
      simp only [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one t).le
    have hl' : (q.totient:ℝ) * Real.log t ≤ q * divisorMass q z := by
      rw [div_mul_eq_mul_div,le_div_iff₀ htq] at hl
      linarith
    have hleft : 0 < (q.totient:ℝ) * Real.log t := mul_pos htq hlog
    rw [div_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hleft hl'
  · gcongr


end Erdos473Selberg

end

section

/- Explicit constants for the real cutoff in the interval Selberg sieve. -/
namespace Erdos473Selberg

open Real

/-- An explicit constant for every interval whose logarithmic length exceeds βH. -/
lemma envelope {H S β u C : ℝ} (hH : 45 ≤ H) (hβ : 0 < β) (hS : β*H ≤ S)
    (hu : 1 ≤ u) (hlog : log (45*β) ≤ u)
    (hpos : 0 < 1/2 - u/(45*β))
    (hcap : 1/((1/2-u/(45*β))*β) + 1/(45*β^2) ≤ C) :
    0 < S/2-log S ∧ 1/(S/2-log S) + 1/S^2 ≤ C/H := by
  let D := 1/2-u/(45*β)
  have hD : 0 < D := hpos
  have hH' : 0 < H := by linarith
  have h0 : 0 < 45*β := by positivity
  have hbase : 45*β ≤ S := (by nlinarith [mul_le_mul_of_nonneg_left hH hβ.le] : 45*β ≤ β*H).trans hS
  have hS' := h0.trans_le hbase
  have hlogS := log_le_sub_one_of_pos (div_pos hS' h0)
  rw [log_div hS'.ne' h0.ne'] at hlogS
  have hR : 1 ≤ S/(45*β) := (one_le_div h0).mpr hbase
  have hlin : log S ≤ u/(45*β)*S := by
    have hr := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hR)
    rw [show u/(45*β)*S = u*(S/(45*β)) by ring]
    nlinarith
  have hden : (D*β)*H ≤ S/2-log S := by
    have v := mul_le_mul_of_nonneg_left hS hD.le
    dsimp [D] at v ⊢
    linarith
  have hden' := (mul_pos (mul_pos hD hβ) hH').trans_le hden
  refine ⟨hden',?_⟩
  have hsquare : (45*β^2)*H ≤ S^2 := by
    have v := mul_le_mul hS hbase h0.le hS'.le
    nlinarith
  calc 1/(S/2-log S)+1/S^2 ≤ 1/((D*β)*H) + 1/((45*β^2)*H) :=
         _root_.add_le_add (one_div_le_one_div_of_le (by positivity) hden)
           (one_div_le_one_div_of_le (by positivity) hsquare)
       _ = (1/(D*β)+1/(45*β^2))/H := by ring
       _ ≤ _ := div_le_div_of_nonneg_right hcap hH'.le

lemma envelope_small {H S : ℝ} (hH : 45 ≤ H) :
    (0.70*H ≤ S → 0 < S/2-log S ∧ 1/(S/2-log S)+1/S^2 ≤ 3.72/H) ∧
    (0.75*H ≤ S → 0 < S/2-log S ∧ 1/(S/2-log S)+1/S^2 ≤ 3.42/H) := by
  constructor
  · intro hS
    exact envelope (β:=0.70) (u:=3.46) hH (by norm_num) hS (by norm_num)
      ((Erdos473LogBounds.log_constant (c:=45*0.70) (δ:=0.46) 3 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) (by norm_num)
  · intro hS
    exact envelope (β:=0.75) (u:=3.53) hH (by norm_num) hS (by norm_num)
      ((Erdos473LogBounds.log_constant (c:=45*0.75) (δ:=0.53) 3 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) (by norm_num)

lemma envelope_medium {H S : ℝ} (hH : 45 ≤ H) :
    (0.55*H ≤ S → 0 < S/2-log S ∧ 1/(S/2-log S)+1/S^2 ≤ 5.1/H) ∧
    (0.60*H ≤ S → 0 < S/2-log S ∧ 1/(S/2-log S)+1/S^2 ≤ 4.7/H) := by
  constructor
  · intro hS
    exact envelope (β:=0.55) (u:=3.22) hH (by norm_num) hS (by norm_num)
      ((Erdos473LogBounds.log_constant (c:=45*0.55) (δ:=0.22) 3 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) (by norm_num)
  · intro hS
    exact envelope (β:=0.60) (u:=3.30) hH (by norm_num) hS (by norm_num)
      ((Erdos473LogBounds.log_constant (c:=45*0.60) (δ:=0.30) 3 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) (by norm_num)

lemma envelope_root {H S : ℝ} (hH : 45 ≤ H) :
    (0.30*H ≤ S → 0 < S/2-log S ∧ 1/(S/2-log S)+1/S^2 ≤ 11.3/H) ∧
    (0.36*H ≤ S → 0 < S/2-log S ∧ 1/(S/2-log S)+1/S^2 ≤ 8.9/H) := by
  constructor
  · intro hS
    exact envelope (β:=0.30) (u:=2.61) hH (by norm_num) hS (by norm_num)
      ((Erdos473LogBounds.log_constant (c:=45*0.30) (δ:=0.61) 2 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) (by norm_num)
  · intro hS
    exact envelope (β:=0.36) (u:=2.79) hH (by norm_num) hS (by norm_num)
      ((Erdos473LogBounds.log_constant (c:=45*0.36) (δ:=0.79) 2 (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
      (by norm_num) (by norm_num)

theorem interval_prime_envelope {x y H C : ℝ} {q : ℕ} (c : ℕ) (hxy : x < y) (hq : 0 < q)
    (hroot : sqrt ((y-x)/q) ≤ x) (hs : 1 ≤ log ((y-x)/q))
    (h : let S := log ((y-x)/q); 0 < S/2-log S ∧ 1/(S/2-log S)+1/S^2 ≤ C/H) :
    (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => Nat.ModEq q p c ∧ p.Prime)).card : ℝ)
      ≤ C * (y-x) / ((q.totient:ℝ)*H) := by
  let N := (y-x)/q
  let S := log N
  let t := sqrt N/S
  have hN : 0 < N := div_pos (sub_pos.mpr hxy) (by exact_mod_cast hq)
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one hs
  have ht : 0 < t := div_pos (sqrt_pos.mpr hN) hS
  have ident : log t = S/2-log S := by
    rw [show t = sqrt N/S from rfl,log_div (sqrt_pos.mpr hN).ne' hS.ne',log_sqrt hN.le]
  have ht1 : 1 < t := (log_pos_iff ht.le).mp (by rw [ident]; exact h.1)
  have hx := (sqrt_nonneg N).trans hroot
  have tx : t ≤ x := (div_le_self (sqrt_nonneg N) hs).trans hroot
  have sieve := interval_prime_upper c hx hxy.le tx hq ht1
  have sqt : t^2 = N/S^2 := by rw [show t = sqrt N/S from rfl,div_pow,sq_sqrt hN.le]
  have htot : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq' : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hN' : N ≤ (y-x)/q.totient := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy.le) htot hq'
  apply sieve.trans
  rw [ident,sqt]
  calc _ ≤ (y-x)/((q.totient:ℝ)*(S/2-log S)) + ((y-x)/q.totient)/S^2 :=
            _root_.add_le_add le_rfl (div_le_div_of_nonneg_right hN' (sq_nonneg _))
       _ = ((y-x)/q.totient) * (1/(S/2-log S)+1/S^2) := by rw [← div_div]; ring
       _ ≤ ((y-x)/q.totient) * (C/H) := mul_le_mul_of_nonneg_left h.2 (by positivity)
       _ = _ := by ring

lemma root_of_window {n x y : ℝ} {q : ℕ} (hn : 0 < n) (hH : 45 ≤ log n)
    (hx : n-0.11*(n/log n) ≤ x) (hy : y ≤ n+0.105*(n/log n))
    (hxy : x ≤ y) (hq : 0 < q) : sqrt ((y-x)/q) ≤ x := by
  have hp : 1 ≤ log n := by linarith
  have hL := div_le_self hn.le hp
  have hx' : n/2 ≤ x := by linarith
  have hn4 : 4 ≤ n := by linarith [log_le_sub_one_of_pos hn]
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hu : (y-x)/q ≤ n := (div_le_self (sub_nonneg.mpr hxy) hq').trans (by linarith)
  have hs : sqrt n ≤ n/2 := (sqrt_le_iff).mpr ⟨by positivity, by nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hn4)]⟩
  exact (sqrt_le_sqrt hu).trans (hs.trans hx')

end Erdos473Selberg

end
