module

public import Erdos473.Imports
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Factorial ratios and Chebyshev bounds

A period-30 factorial ratio gives explicit bounds for the Chebyshev functions. A finite
balanced linear combination of log-factorials then estimates the change in prime mass
between two endpoints.
-/

@[expose] public section

section

/- A quantitative prime interval bound from a period-30 factorial ratio. -/
namespace Erdos473Chebyshev30

open Real Finset Chebyshev
open scoped ArithmeticFunction

noncomputable section

def logFac (n : ℕ) := log (n.factorial : ℝ)

lemma logFac_sum (n : ℕ) : logFac n = ∑ k ∈ Ioc 0 n, log (k:ℝ) := by
  induction n with
  | zero => simp [logFac]
  | succ n ih =>
    rw [sum_Ioc_succ_top (by omega : 0 ≤ n),←ih]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp only [logFac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [Real.log_mul (by positivity) hn,add_comm]

lemma logFac_weights (n M : ℕ) (hn : n≤M) :
    logFac n = ∑ d ∈ Ioc 0 M, (↑(n/d):ℝ)*Λ d := by
  rw [logFac_sum]
  calc
    _ = ∑ k ∈ Ioc 0 n, ∑ d ∈ Ioc 0 M, if d ∣ k then Λ d else 0 := by
      apply sum_congr rfl
      intro k hmem
      obtain ⟨hk,hkn⟩ := mem_Ioc.mp hmem
      rw [←sum_filter,←ArithmeticFunction.vonMangoldt_sum]
      congr 1
      ext d
      simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Ioc]
      constructor
      · intro h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk,(Nat.le_of_dvd hk h.1).trans (hkn.trans hn)⟩,h.1⟩
      · rintro ⟨_,hd⟩
        exact ⟨hd,hk.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]

def kernel (j : ℕ) : ℝ :=
  logFac (30*j) - logFac (15*j) - logFac (10*j) - logFac (6*j) + logFac j

lemma step_weights (v : ℕ) :
    v/2+v/3+v/5 ≤ v+v/30 ∧ v+v/30 ≤ v/2+v/3+v/5+1 := by
  omega

lemma quotient_swap (j d v f : ℕ) (h : f*v=30) :
    (v*j)/d = (30*j/d)/f := by
  have hf : 0 < f := by
    by_contra! hl
    have hz : f=0 := by omega
    rw [hz] at h
    simp at h
  rw [Nat.div_right_comm (30*j) d f, ←h,Nat.mul_assoc, Nat.mul_div_cancel_left _ hf]

lemma kernel_expand (j : ℕ) :
    kernel j = ∑ d ∈ Ioc 0 (30*j), ((↑(30*j/d):ℝ) - ↑(30*j/d/2) -
      ↑(30*j/d/3) - ↑(30*j/d/5) + ↑(30*j/d/30))*Λ d := by
  unfold kernel
  rw [logFac_weights (30*j) (30*j) le_rfl, logFac_weights (15*j) (30*j) (by omega),
    logFac_weights (10*j) (30*j) (by omega),logFac_weights (6*j) (30*j) (by omega),
    logFac_weights j (30*j) (by omega)]
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [quotient_swap j d 15 2 (by decide),quotient_swap j d 10 3 (by decide),
    quotient_swap j d 6 5 (by decide), show j/d=30*j/d/30 by simpa using quotient_swap j d 1 30 (by decide)]
  ring

lemma psi_kernel (j : ℕ) :
    kernel j ≤ psi (30*j:ℕ) ∧ psi (30*j:ℕ) ≤ kernel j + psi (5*j:ℕ) := by
  rw [kernel_expand]
  simp only [psi, Nat.floor_natCast]
  let v (d : ℕ) : ℝ := ↑(30*j/d) - ↑(30*j/d/2) - ↑(30*j/d/3) - ↑(30*j/d/5) + ↑(30*j/d/30)
  have hbound (d : ℕ) : 0 ≤ v d ∧ v d ≤ 1 := by
    let t := 30*j/d
    have hl : (↑(t/2):ℝ)+↑(t/3)+↑(t/5) ≤ ↑t+↑(t/30) := by exact_mod_cast (step_weights t).1
    have hu : (↑t:ℝ)+↑(t/30) ≤ ↑(t/2)+↑(t/3)+↑(t/5)+1 := by exact_mod_cast (step_weights t).2
    change 0 ≤ (↑t:ℝ)-↑(t/2)-↑(t/3)-↑(t/5)+↑(t/30) ∧ _ ≤ 1
    change _ ∧ (↑t:ℝ)-↑(t/2)-↑(t/3)-↑(t/5)+↑(t/30) ≤ 1
    constructor <;> linarith
  have pos (d : ℕ) := ArithmeticFunction.vonMangoldt_nonneg (n:=d)
  have s : Ioc 0 (5*j) ⊆ Ioc 0 (30*j) := by intro d hd; simp only [mem_Ioc] at *; omega
  constructor
  · apply sum_le_sum; intro d _
    simpa using mul_le_mul_of_nonneg_right (hbound d).2 (pos d)
  · change _ ≤ (∑ d ∈ Ioc 0 (30*j),v d*Λ d) + _
    rw [←sub_le_iff_le_add,←sum_sdiff_eq_sub s]
    calc
      _ = ∑ d ∈ Ioc 0 (30*j) \ Ioc 0 (5*j), v d*Λ d := by
        apply sum_congr rfl
        intro d hd
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hd
        obtain ⟨hdp,hdu⟩ := mem_Ioc.mp ha
        have hlo : 5*j<d := by simp only [mem_Ioc] at hb; omega
        have hv : 1 ≤ 30*j/d := (Nat.one_le_div_iff hdp).mpr hdu
        have hw : 30*j/d < 6 := (Nat.div_lt_iff_lt_mul hdp).mpr (by omega)
        have val : v d=1 := by
          dsimp [v]
          have : 30*j/d=1 ∨ 30*j/d=2 ∨ 30*j/d=3 ∨ 30*j/d=4 ∨ 30*j/d=5 := by omega
          rcases this with h|h|h|h|h <;> norm_num [h]
        simp [val]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intro d _ _; exact mul_nonneg (hbound d).1 (pos d))

def mainTerm (x : ℝ) := x*log x - x

lemma logFac_stirling (m : ℕ) (hm : 0 < m) :
    mainTerm m ≤ logFac m ∧ logFac m ≤ mainTerm m + 1 + log (2*m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hlow := Stirling.log_stirlingSeq_bounded_by_constant j
  have hu := Stirling.log_stirlingSeq'_antitone (show 0 ≤ j by omega)
  change log (Stirling.stirlingSeq (j+1)) ≤ log (Stirling.stirlingSeq 1) at hu
  rw [Stirling.stirlingSeq_one, Real.log_div (exp_pos _).ne' (by positivity),log_exp,
    log_sqrt (by norm_num)] at hu
  have hf := Stirling.log_stirlingSeq_formula (j+1)
  rw [log_div (by positivity) (exp_pos _).ne',log_exp] at hf
  have ht : 0 ≤ log (2*((j+1:ℕ):ℝ)) := log_nonneg (by push_cast; nlinarith)
  simp only [mainTerm,logFac]
  constructor <;> nlinarith [log_two_lt_d9, log_two_gt_d9]

abbrev slope : ℝ := (14*log 2+9*log 3+5*log 5)/30

lemma slope_bounds : 0.9212 < slope ∧ slope < 0.9214 := by
  unfold slope
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

lemma main_kernel (j : ℕ) (hj : 0 < j) :
    mainTerm (30*j) - mainTerm (15*j) - mainTerm (10*j) - mainTerm (6*j) + mainTerm j =
      slope*(30*j) := by
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have h30 : log (30:ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  have h15 : log (15:ℝ) = log 3+log 5 := by
    rw [show (15:ℝ)=3*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  have h10 : log (10:ℝ) = log 2+log 5 := by
    rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  have h6 : log (6:ℝ) = log 2+log 3 := by
    rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  unfold mainTerm slope
  rw [log_mul (by norm_num : (30:ℝ)≠0) hj', log_mul (by norm_num : (15:ℝ)≠0) hj',
    log_mul (by norm_num : (10:ℝ)≠0) hj', log_mul (by norm_num : (6:ℝ)≠0) hj',h30,h15,h10,h6]
  ring

lemma kernel_est (j : ℕ) (hj : 10000000000 ≤ j) :
    0.921*(30*j:ℝ) ≤ kernel j ∧ kernel j ≤ 0.922*(30*j:ℝ) := by
  have jp : 0 < j := by omega
  have jreal : (10000000000:ℝ) ≤ j := by exact_mod_cast hj
  have hb (k : ℕ) (hk : 1 ≤ k) (hk30 : k ≤ 30) :
      mainTerm ((k:ℝ)*j) ≤ logFac (k*j) ∧
        logFac (k*j) ≤ mainTerm ((k:ℝ)*j) + 1 + log (60*j) := by
    have h := logFac_stirling (k*j) (Nat.mul_pos hk jp)
    push_cast at h
    have hk' : (k:ℝ) ≤ 30 := by exact_mod_cast hk30
    have hprod := mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ j by positivity)
    have hl : log (2*((k:ℝ)*j)) ≤ log (60*j) := log_le_log (by positivity) (by linarith)
    exact ⟨h.1,h.2.trans (by linarith)⟩
  have h30 := hb 30 (by decide) (by decide)
  have h15 := hb 15 (by decide) (by decide)
  have h10 := hb 10 (by decide) (by decide)
  have h6 := hb 6 (by decide) (by decide)
  have h1 := hb 1 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at h30 h15 h10 h6 h1
  have hlog : log (60*(j:ℝ)) ≤ 0.001*(j:ℝ) := by
    have hsp : 0 < sqrt (60*(j:ℝ)) := sqrt_pos.mpr (by positivity)
    have h := log_le_sub_one_of_pos hsp
    rw [log_sqrt (by positivity)] at h
    have eq := sq_sqrt (by positivity : 0 ≤ 60*(j:ℝ))
    have hr : sqrt (60*(j:ℝ)) ≤ 0.0005*j := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr jreal) (by positivity : (0:ℝ)≤j)]
    linarith
  have hlow := mul_le_mul_of_nonneg_right slope_bounds.1.le (by positivity : (0:ℝ) ≤ 30*j)
  have hhigh := mul_le_mul_of_nonneg_right slope_bounds.2.le (by positivity : (0:ℝ) ≤ 30*j)
  unfold kernel
  constructor <;> linarith [main_kernel j jp]

lemma sqrt_error {x : ℝ} (hx : 10000000000 ≤ x) :
    2*sqrt x*log x ≤ 0.001*x := by
  have xp : 0 < x := by linarith
  have hr : 100000 ≤ sqrt x := le_sqrt_of_sq_le (by norm_num; exact hx)
  have h10 : log (10:ℝ) < 2.4 := by
    rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9,log_five_lt_d9]
  have hbase : log (100000:ℝ) ≤ 12 := by
    rw [show (100000:ℝ) = 10^5 by norm_num,log_pow]
    norm_num
    linarith
  have hl := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr xp) (by norm_num : (0:ℝ)<100000))
  rw [log_div (sqrt_pos.mpr xp).ne' (by norm_num),log_sqrt xp.le] at hl
  have hlog' : log x ≤ 0.0004*sqrt x := by linarith
  have t := mul_le_mul_of_nonneg_left hlog' (sqrt_nonneg x)
  nlinarith [sq_sqrt xp.le]

lemma psi_large_upper {x : ℝ} (hx : 10000000000 ≤ x) : psi x ≤ 1.4*x := by
  have h := psi_le (show 1 ≤ x by linarith)
  have h4 : log (4:ℝ) < 1.399 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  linarith [sqrt_error hx,mul_le_mul_of_nonneg_right h4.le (show 0 ≤ x by linarith)]

lemma psi_coarse (k : ℕ) (hk : 10000000000 ≤ k) :
    psi (6480*k:ℕ) ≤ 1.108 * (6480*(k:ℝ)) := by
  have s₁ := (psi_kernel (216*k)).2
  have s₂ := (psi_kernel (36*k)).2
  have s₃ := (psi_kernel (6*k)).2
  have e₁ := (kernel_est (216*k) (by omega)).2
  have e₂ := (kernel_est (36*k) (by omega)).2
  have e₃ := (kernel_est (6*k) (by omega)).2
  have e₄ := psi_large_upper (x:=(30*k:ℕ)) (by exact_mod_cast (show 10000000000 ≤ 30*k by omega))
  norm_num only [←Nat.mul_assoc] at s₁ s₂ s₃
  norm_num at s₁ s₂ s₃ e₁ e₂ e₃ e₄ ⊢
  linarith

/-- Uniform unconditional bounds at real arguments, including endpoint rounding. -/
theorem ordinary_bounds (x : ℝ) (hx : 100000000000000 ≤ x) :
    0.9209*x ≤ psi x ∧ psi x ≤ 1.1081*x ∧ 0.9199*x ≤ theta x ∧ theta x ≤ 1.1081*x := by
  let n := ⌊x⌋₊
  have hn : 100000000000000 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by norm_num;exact hx)
  have hlo : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hhi : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  let k := n/6480+1
  let j := n/30
  have hk : 10000000000 ≤ k := by dsimp [k]; omega
  have hj : 10000000000 ≤ j := by dsimp [j]; omega
  have hku : 6480*k ≤ n+6480 := by dsimp [k]; omega
  have hkl : n+1 ≤ 6480*k := by dsimp [k]; omega
  have hju : 30*j ≤ n := by dsimp [j]; omega
  have hjl : n ≤ 30*j+30 := by dsimp [j]; omega
  have hku' : (6480:ℝ)*k ≤ n+6480 := by exact_mod_cast hku
  have hkl' : (n:ℝ)+1 ≤ 6480*k := by exact_mod_cast hkl
  have hju' : (30:ℝ)*j ≤ n := by exact_mod_cast hju
  have hjl' : (n:ℝ) ≤ 30*j+30 := by exact_mod_cast hjl
  have hu := psi_coarse k hk
  have hl := (psi_kernel j).1
  push_cast at hu hl
  have hp : psi x ≤ 1.1081*x := by
    linarith [psi_mono (le_trans hhi.le hkl')]
  have hl' : 0.9209*x ≤ psi x := by
    linarith [(kernel_est j hj).1,psi_mono (le_trans hju' hlo)]
  have diff := psi_sub_theta_le (show 1 ≤ x by linarith)
  exact ⟨hl',hp,by linarith [sqrt_error (show 10000000000 ≤ x by linarith)],(theta_le_psi x).trans hp⟩

/-- The prime mass in (n,1.21 n] exceeds .004 n throughout the uncertified range. -/
theorem theta_short (n : ℕ) (hn : 90953418231753380142 ≤ n) :
    0.004*(n:ℝ) < theta (1.21*n) - theta (n:ℝ) := by
  let k := n/6480+1
  let y := 121*n/3000
  have hk : 1000000000000000 ≤ k := by dsimp [k]; omega
  have hy : 10000000000 ≤ y := by dsimp [y]; omega
  have h1 : n ≤ 6480*k := by dsimp [k]; omega
  have h2 : 6480*k ≤ n+6480 := by dsimp [k]; omega
  have h3 : 3000*y ≤ 121*n := by dsimp [y]; omega
  have h4 : 121*n ≤ 3000*y+3000 := by dsimp [y]; omega
  have h3' : (30*y:ℝ) ≤ 1.21*(n:ℝ) := by
    have ht : (3000:ℝ)*y ≤ 121*n := by exact_mod_cast h3
    linarith
  have h4' : 1.21*(n:ℝ) ≤ 30*y+30 := by
    have ht : 121*(n:ℝ) ≤ 3000*y+3000 := by exact_mod_cast h4
    linarith
  have h2' : (6480:ℝ)*k ≤ n+6480 := by exact_mod_cast h2
  have hn' : (90953418231753380142:ℝ) ≤ n := by exact_mod_cast hn
  have h30y : (10000000000000000:ℝ) ≤ 30*y := by linarith
  have hθ₁ := theta_le_psi (n:ℝ)
  have hψ₁ := psi_mono (show (n:ℝ) ≤ (6480*k:ℕ) by exact_mod_cast h1)
  have hψ₂ := psi_coarse k (by omega)
  have hlo := (kernel_est y hy).1
  have hψ₃ := (psi_kernel y).1
  have hθ₂ := psi_sub_theta_le (x:=30*y) (by linarith : (1:ℝ) ≤ 30*y)
  have hθ₃ := theta_mono h3'
  push_cast at hψ₁ hψ₂ hψ₃
  linarith [sqrt_error (show 10000000000 ≤ 30*(y:ℝ) by linarith)]

/-- Every short interval in the certified range contains quantitatively many primes. -/
theorem prime_count (n : ℕ) (hn : 90953418231753380142 ≤ n) :
    0.004*(n:ℝ)/log (1.21*n) <
      (((Ioc n ⌊1.21*(n:ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
  let y := 1.21*(n:ℝ)
  have hn' : (90953418231753380142:ℝ) ≤ n := by exact_mod_cast hn
  have hny : (n:ℝ) ≤ y := by dsimp [y]; linarith
  have hnly : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by dsimp [y]; positivity)).mpr hny
  let P := (Ioc n ⌊y⌋₊).filter Nat.Prime
  have sub : Nat.primesLE n ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hnly,(Nat.mem_primesLE.mp hp).2⟩
  have he : P = Nat.primesLE ⌊y⌋₊ \ Nat.primesLE n := by
    ext v
    simp only [P,mem_filter,mem_Ioc,mem_sdiff,Nat.mem_primesLE]
    grind
  have mass : theta y - theta (n:ℝ) = ∑ p ∈ P, log p := by
    rw [he,sum_sdiff_eq_sub sub,theta_eq_sum_primesLE,theta_eq_sum_primesLE_log]
  have upper : (∑ p ∈ P, log p) ≤ P.card*log y := by
    calc
      _ ≤ ∑ _p ∈ P,log y := by
        apply sum_le_sum
        intro v hv
        have hm := mem_filter.mp hv
        apply log_le_log (by exact_mod_cast hm.2.pos)
        exact (Nat.le_floor_iff (by dsimp [y]; positivity)).mp (mem_Ioc.mp hm.1).2
      _ = _ := by simp
  apply (div_lt_iff₀ (log_pos (by linarith : 1<y))).mpr
  exact (theta_short n hn).trans_le (mass ▸ upper)

end
end Erdos473Chebyshev30

end

section

/- Estimates for finite factorial ratios whose linear logarithmic terms cancel. -/
namespace Erdos473Balanced
open Finset Real Erdos473Chebyshev30
open scoped ArithmeticFunction
noncomputable section

def factorialSum (S : Finset ℕ) (b : ℕ → ℝ) (N : ℕ) := ∑ j ∈ S,b j*logFac (N/j)
def floorSum (S : Finset ℕ) (b : ℕ → ℝ) (k : ℕ) := ∑ j ∈ S,b j*(k/j:ℕ)
def growth (S : Finset ℕ) (b : ℕ → ℝ) := -(∑ j ∈ S,b j*log j/j)
def height (S : Finset ℕ) (b : ℕ → ℝ) := ∑ j ∈ S, |b j|

lemma factorial_expansion (S : Finset ℕ) (b : ℕ → ℝ) (N : ℕ) :
    factorialSum S b N=∑ d ∈ Ioc 0 N,floorSum S b (N/d)*ArithmeticFunction.vonMangoldt d := by
  unfold factorialSum floorSum
  simp only [sum_mul]
  calc
    _ = ∑ j ∈ S,∑ d ∈ Ioc 0 N,b j*((↑(N/j/d):ℝ)*ArithmeticFunction.vonMangoldt d) := by
      apply sum_congr rfl;intro j _
      rw [logFac_weights (N/j) N (Nat.div_le_self ..),mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl;intro d _
      apply sum_congr rfl;intro j _
      rw [Nat.div_right_comm N j d,mul_assoc]

lemma logfac_floor {y : ℝ} (hy : 1≤y) : |logFac ⌊y⌋₊-mainTerm y| ≤ 2+log (2*y) := by
  let k := ⌊y⌋₊
  have k1 : 1≤k := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
  have hp : (0:ℝ)<k := by exact_mod_cast k1
  have yp : 0<y := by linarith
  have lo : (k:ℝ)≤y := Nat.floor_le yp.le
  have hi : y<(k:ℝ)+1 := Nat.lt_floor_add_one y
  have lg := log_le_sub_one_of_pos (div_pos yp hp)
  rw [log_div yp.ne' hp.ne'] at lg
  have km := mul_le_mul_of_nonneg_right lg hp.le
  simp only [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at km
  have lm := log_le_log hp lo
  have ly := log_nonneg hy
  have d := sub_nonneg.mpr lo
  have a := mul_nonneg d ly
  have e := mul_le_mul_of_nonneg_right (by linarith : y-(k:ℝ) ≤ 1) ly
  have st := logFac_stirling k k1
  have l2 := log_le_log (by positivity : (0:ℝ) < 2*k) (show 2*(k:ℝ) ≤ 2*y by linarith)
  have ly2 := log_le_log yp (show y≤2*y by linarith)
  change |logFac k-mainTerm y| ≤ _
  unfold mainTerm at st ⊢
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right lm hp.le]

lemma factorial_estimate {S : Finset ℕ} {b : ℕ → ℝ} {N : ℕ} (hp : 0<N)
    (hS : ∀ j∈S,0<j ∧ j≤N) (balance : ∑ j∈S,b j/j=0) :
    |factorialSum S b N - growth S b * N| ≤ height S b*(2+log (2*N)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hp
  have ideals : (∑ j∈S,b j*mainTerm ((N:ℝ)/j)) = growth S b*N := by
    calc
      _ = ∑ j∈S,(((N:ℝ)*log N-N)*(b j/j) - (N:ℝ)*(b j*log j/j)) := by
        apply sum_congr rfl;intro j hj
        have jp : (0:ℝ)<j := by exact_mod_cast (hS j hj).1
        simp only [mainTerm,log_div hn.ne' jp.ne']; ring
      _ = _ := by rw [sum_sub_distrib,←mul_sum,←mul_sum,balance];unfold growth;ring
  rw [←ideals,factorialSum,←sum_sub_distrib]
  calc
    _ ≤ ∑ j∈S,|b j * logFac (N/j) - b j*mainTerm ((N:ℝ)/j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈S,|b j| *(2+log (2*N)) := by
      apply sum_le_sum;intro j hj
      obtain ⟨jp,ju⟩ := hS j hj
      have jp' : (0:ℝ)<j := by exact_mod_cast jp
      have j1 : (1:ℝ)≤j := by exact_mod_cast jp
      have hdiv : (1:ℝ)≤(N:ℝ)/j := (le_div_iff₀ jp').mpr (by simpa using (show (j:ℝ)≤N by exact_mod_cast ju))
      have ub : (N:ℝ)/j ≤ N := div_le_self hn.le j1
      have l := logfac_floor hdiv
      rw [Nat.floor_div_natCast,Nat.floor_natCast] at l
      rw [←mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (l.trans (by linarith [log_le_log (by positivity : 0<2*((N:ℝ)/j)) (show 2*((N:ℝ)/j)≤2*N by linarith)])) (abs_nonneg _)
    _ = _ := by rw [height,sum_mul]

lemma floorSum_gap (S : Finset ℕ) (b : ℕ → ℝ) (balance : ∑ j∈S,b j/j=0)
    (hs : ∀ j∈S,0<j) (u v : ℕ) :
    |floorSum S b u-floorSum S b v| ≤ height S b := by
  have zero (n : ℕ) : (∑ j∈S,b j*((n:ℝ)/j))=0 := by
    calc
      _ = (n:ℝ)*∑ j∈S,b j/j := by rw [mul_sum];apply sum_congr rfl;intro j _;ring
      _ = _ := by rw [balance,mul_zero]
  have move (n : ℕ) : floorSum S b n =
      ∑ j∈S,b j*((n/j:ℕ)-(n:ℝ)/j) := by
    simp_rw [mul_sub,sum_sub_distrib,zero,sub_zero,floorSum]
  rw [move,move,←sum_sub_distrib]
  calc
    _ ≤ ∑ j∈S,|b j*((u/j:ℕ)-(u:ℝ)/j)-b j*((v/j:ℕ)-(v:ℝ)/j)| := abs_sum_le_sum_abs _ _
    _ ≤ height S b := by
      apply sum_le_sum;intro j hj
      have jp : (0:ℝ)<j := by exact_mod_cast hs j hj
      have rem (n : ℕ) : (n/j:ℕ) ≤ (n:ℝ)/j ∧ (n:ℝ)/j < (n/j:ℕ)+1 := by
        have eq : ⌊(n:ℝ)/j⌋₊=n/j := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
        rw [←eq]
        exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
      rw [←mul_sub,abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      obtain ⟨lu,uu⟩ := rem u
      obtain ⟨lv,uv⟩ := rem v
      exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma short_interval {S : Finset ℕ} {b : ℕ → ℝ} {M N : ℕ} (hm : 0<M) (hmn : M≤N)
    (hS : ∀ j∈S,0<j ∧ j≤M) (balance : ∑ j∈S,b j/j=0) {E : ℝ}
    (error :
      ∑ d∈Ioc 0 N, (floorSum S b (N/d)-floorSum S b (M/d)-(if M<d then 1 else 0))*
        ArithmeticFunction.vonMangoldt d ≤ E) :
    growth S b*((N:ℝ)-M)-2*height S b*(2+log (2*N))-E ≤ Chebyshev.psi N-Chebyshev.psi M := by
  have r1 := factorial_estimate (lt_of_lt_of_le hm hmn) (fun j hj => ⟨(hS j hj).1,(hS j hj).2.trans hmn⟩) balance
  have r2 := factorial_estimate hm hS balance
  have hlog := log_le_log (by positivity : (0:ℝ)<2*M) (show (2:ℝ)*M ≤ 2*N by exact_mod_cast Nat.mul_le_mul_left 2 hmn)
  have wh := mul_le_mul_of_nonneg_left hlog (show 0≤height S b from sum_nonneg (fun j _ =>abs_nonneg (b j)))
  have sumM : (∑ d∈Ioc 0 N,floorSum S b (M/d)*ArithmeticFunction.vonMangoldt d)=factorialSum S b M := by
    rw [factorial_expansion]
    symm
    apply sum_subset_zero_on_sdiff (fun d hd => by simp only [mem_Ioc] at *;omega) ?_ (fun _ _ =>rfl)
    intro d hd
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hd
    have md : M<d := by simp only [mem_Ioc] at hi ho;omega
    simp [Nat.div_eq_of_lt md,floorSum]
  have select : (∑ d∈Ioc 0 N, (if M<d then (1:ℝ) else 0)*ArithmeticFunction.vonMangoldt d) =
      Chebyshev.psi N-Chebyshev.psi M := by
    rw [Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast,Nat.floor_natCast]
    have eq := sum_Ioc_consecutive (fun d => ArithmeticFunction.vonMangoldt d) (Nat.zero_le M) hmn
    simp only [ite_mul,one_mul,zero_mul,←sum_filter]
    have f : (Ioc 0 N).filter (M<·)=Ioc M N := by ext d;simp only [mem_Ioc,mem_filter];omega
    rw [f,←eq];ring
  simp only [sub_mul,sum_sub_distrib,←factorial_expansion,sumM,select] at error
  obtain ⟨low,_⟩ := abs_le.mp r1
  obtain ⟨_,high⟩ := abs_le.mp r2
  linarith

end
end Erdos473Balanced

end
