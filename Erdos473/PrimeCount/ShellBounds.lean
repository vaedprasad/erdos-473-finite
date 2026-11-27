module

public import Erdos473.PrimeCount.Factorial
public import Erdos473.Sieve

/-!
# Prime estimates on quotient intervals

For a large natural number `N`, integers with the same quotient `N / d` lie in short
intervals. The Selberg sieve bounds the prime contribution from each interval. The
resulting criterion reduces the desired prime count to a finite weighted sum.
-/

@[expose] public section

section

/- A finite one-dimensional criterion for prime mass in the final thirty-fourth part. -/
namespace Erdos473OrdinaryCriterion

open Finset Real Chebyshev Erdos473Balanced Erdos473Chebyshev30 Erdos473Selberg
noncomputable section

def bottom (N : ℕ) := 33*N/34
def shell (N m : ℕ) := (Ioc (N/(m+1)) (N/m)).filter Nat.Prime
def extend (w : ℕ → ℝ) (v : ℕ) := w v+(if v=0 then 1 else 0)
def excess (w : ℕ → ℝ) (m : ℕ) :=
  max 0 (w m - min (extend w (33*m/34)) (extend w ((33*(m+1)-1)/34)))

lemma quotient_envelope (w : ℕ → ℝ) (N d : ℕ) (dp : 0<d) :
    w (N/d) - w (bottom N/d) - (if bottom N<d then 1 else 0) ≤ excess w (N/d) := by
  let m:=N/d
  let z:=33*N/d
  have eq : bottom N/d=z/34 := Nat.div_right_comm (33*N) 34 d
  have low : 33*m ≤ z := (Nat.le_div_iff_mul_le dp).mpr (by
    have := Nat.mul_le_mul_left 33 (Nat.div_mul_le_self N d);simpa [m,Nat.mul_assoc] using this)
  have high : z < 33*(m+1) := (Nat.div_lt_iff_lt_mul dp).mpr (by
    have := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ N dp) (show 0<33 by decide)
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,m] using this)
  have choices : z/34=33*m/34 ∨ z/34=(33*(m+1)-1)/34 := by omega
  have zero : bottom N<d ↔ bottom N/d=0 := (Nat.div_eq_zero_iff_lt dp).symm
  change w m - _ - _ ≤ excess w m
  have sub : min (extend w (33*m/34)) (extend w ((33*(m+1)-1)/34)) ≤ extend w (bottom N/d) := by
    rw [eq]
    rcases choices with hh|hh <;> rw [hh] <;> first | exact min_le_left _ _ | exact min_le_right _ _
  simp only [zero]
  unfold excess
  apply le_trans _ (le_max_right _ _)
  unfold extend at sub ⊢
  linarith

lemma shell_cost {N m : ℕ} {C : ℝ} (hmpos : 0 < m) (_hnpos : 1 < N)
    (hc : (∑ p ∈ shell N m,log p) ≤ C*(N:ℝ)/(m*(m+1)))
    (w : ℕ → ℝ) :
    (∑ p ∈ shell N m,(w (N/p)-w (bottom N/p)-(if bottom N<p then 1 else 0))*log p)
      ≤ excess w m * (C*(N:ℝ)/(m*(m+1))) := by
  calc
    _ ≤ ∑ p ∈ shell N m,excess w m * log p := by
      apply sum_le_sum;intro p hp
      obtain ⟨hi,pr⟩ := mem_filter.mp hp
      obtain ⟨lo,up⟩ := mem_Ioc.mp hi
      have sl := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp lo
      have su := (Nat.le_div_iff_mul_le hmpos).mp up
      have h₁ : m≤N/p := (Nat.le_div_iff_mul_le pr.pos).mpr (by simpa [Nat.mul_comm] using su)
      have h₂ : N/p < m+1 := (Nat.div_lt_iff_lt_mul pr.pos).mpr (by simpa [Nat.mul_comm] using sl)
      have eq : N/p=m := by omega
      have val := quotient_envelope w N p pr.pos
      rw [eq] at val
      exact mul_le_mul_of_nonneg_right (by simpa only [eq] using val) (log_nonneg (by exact_mod_cast pr.one_le))
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left hc (le_max_left _ _)

lemma strip_sum (f : ℕ → ℝ) (N T : ℕ) :
    (∑ d ∈ (Ioc (N/(T+1)) N).filter Nat.Prime,f d)=∑ m ∈ Icc 1 T, ∑ d ∈ shell N m,f d := by
  induction T with
  | zero => simp [shell]
  | succ T ih =>
    have hmono : N/(T+2) ≤ N/(T+1) := Nat.div_le_div_left (by omega) (by omega)
    have hs := sum_Ioc_consecutive (fun d => if d.Prime then f d else 0) hmono (Nat.div_le_self N (T+1))
    simp only [←sum_filter] at hs
    rw [show T+1+1=T+2 by omega,←hs,ih,sum_Icc_succ_top (a:=1) (by omega)]
    simp only [shell]; rw [add_comm]

lemma weighted_primes_split (x : ℕ) (f : ℕ → ℝ) (cap : ℝ) (cap_f : ∀ d, f d≤cap) :
    (∑ d∈Ioc 0 x,f d*ArithmeticFunction.vonMangoldt d) ≤
    ∑ d∈(Ioc 0 x).filter Nat.Prime,f d*log d + cap*(psi x-theta x) := by
  rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,mul_sum,
      ←sum_filter_add_sum_filter_not (Ioc 0 x) Nat.Prime (fun d => f d*ArithmeticFunction.vonMangoldt d)]
  apply add_le_add
  · apply sum_le_sum;intro d hd;rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hd).2]
  · exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (cap_f d) ArithmeticFunction.vonMangoldt_nonneg

lemma residual_bound {S : Finset ℕ} {b : ℕ → ℝ} {N T : ℕ} (np : 1<N)
    (hs : ∀ j∈S,0<j) (balance : ∑ j∈S,b j/j=0) (C : ℕ → ℝ)
    (hc : ∀ m∈Icc 1 T, (∑ p ∈ shell N m,log p) ≤ C m*(N:ℝ)/(m*(m+1))) :
    (∑ d∈Ioc 0 N, (floorSum S b (N/d)-floorSum S b (bottom N/d)-(if bottom N<d then 1 else 0))*
      ArithmeticFunction.vonMangoldt d) ≤
    (N:ℝ)*(∑ m∈Icc 1 T,(excess (floorSum S b) m*C m)/(m*(m+1))) +
       height S b*(psi (N/(T+1):ℕ)+psi N-theta N) := by
  let w := floorSum S b
  let f (d : ℕ) := w (N/d)-w (bottom N/d)-(if bottom N<d then 1 else 0)
  have cf (d : ℕ) : f d≤height S b := by
    have fg := (le_abs_self _).trans (floorSum_gap S b balance hs (N/d) (bottom N/d))
    dsimp [f,w];split_ifs <;> linarith
  have pq := weighted_primes_split N f (height S b) cf
  have divu := Nat.div_le_self N (T+1)
  have sp := sum_Ioc_consecutive (fun d => if d.Prime then f d*log d else 0) (Nat.zero_le (N/(T+1))) divu
  simp only [←sum_filter] at sp
  rw [←sp,strip_sum] at pq
  have tail : (∑ d∈(Ioc 0 (N/(T+1))).filter Nat.Prime,f d*log d) ≤ height S b*psi (N/(T+1):ℕ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (theta_le_psi _) (sum_nonneg fun j _ => abs_nonneg (b j)))
    rw [theta,Nat.floor_natCast,mul_sum]
    apply sum_le_sum;intro d hd
    exact mul_le_mul_of_nonneg_right (cf d) (log_nonneg (by exact_mod_cast (mem_filter.mp hd).2.one_le))
  have body : (∑ m∈Icc 1 T,∑ d∈shell N m,f d*log d) ≤
      (N:ℝ)*∑ m∈Icc 1 T,(excess w m*C m)/(m*(m+1)) := by
    rw [mul_sum]
    apply sum_le_sum;intro m hm
    exact (shell_cost (mem_Icc.mp hm).1 np (hc m hm) w).trans_eq (by ring)
  change (∑ d∈Ioc 0 N,f d*ArithmeticFunction.vonMangoldt d) ≤ (N:ℝ)*_+_
  dsimp only [w] at body
  linarith

end
end Erdos473OrdinaryCriterion

end

section

/- Quantitative error budget for the thirty-fourth-part prime-interval criterion. -/
namespace Erdos473OrdinaryReduction
open Finset Real Erdos473Balanced Erdos473OrdinaryCriterion Erdos473Chebyshev30 Chebyshev
noncomputable section

lemma powers {x : ℝ} (hx : 90953418231753380142≤x) : psi x-theta x ≤ 0.000000002*x := by
  have h : 1≤x := by linarith
  have rt : 9000000000≤ sqrt x := le_sqrt_of_sq_le (by linarith)
  have lx : log 4<2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num only [Nat.cast_ofNat];linarith [log_two_lt_d9]
  have one (m : ℕ) (hm : 2≤ m) : psi (x^(1/(m:ℝ))) ≤ (log 4+4)*sqrt x := by
    grw [psi_le_const_mul_self (by positivity),sqrt_eq_rpow x];gcongr;norm_cast
  have up := psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := one 2 (by decide)
  have h3 := one 3 (by decide)
  have h5 := one 5 (by decide)
  simp only [Nat.cast_ofNat,one_div] at h2 h3 h5
  have cap := mul_le_mul_of_nonneg_right lx.le (sqrt_nonneg x)
  nlinarith [sq_sqrt (by linarith : 0≤x),mul_nonneg (sub_nonneg.mpr rt) (sqrt_nonneg x)]

theorem from_envelope {N : ℕ} (hn : 90953418231753380142 ≤ N) {S : Finset ℕ} {b : ℕ → ℝ}
    (hs : ∀ j∈S,0<j ∧ j≤900) (bal : ∑ j∈S,b j/j=0) (ght : 0.99≤growth S b)
    (height_cap : height S b≤412) {C : ℕ → ℝ}
    (hc : ∀ m∈Icc 1 125000,(∑ p∈shell N m,log p) ≤ C m*(N:ℝ)/(m*(m+1)))
    (budget : ∑ m∈Icc 1 125000,(excess (floorSum S b) m*C m)/(m*(m+1)) ≤ 0.0124) :
    0.0127*(N:ℝ)<theta N-theta (33*N/34:ℕ) := by
  have hn' : (90953418231753380142:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ)<N := by linarith
  have err := residual_bound (by omega : 1<N) (fun j hj => (hs j hj).1) bal C hc
  have hm : 900≤bottom N := by unfold bottom;omega
  have hu : bottom N≤N := by unfold bottom;omega
  have base := short_interval (by omega : 0<bottom N) hu (fun j hj => ⟨(hs j hj).1,(hs j hj).2.trans hm⟩) bal err
  have body := mul_le_mul_of_nonneg_left budget np.le
  have htail : (100000000000000:ℝ) ≤ (N/(125000+1):ℕ) := by exact_mod_cast (show 100000000000000 ≤ N/(125000+1) by omega)
  have tail := (ordinary_bounds (N/(125000+1):ℕ) htail).2.1
  have div : (N/(125000+1):ℕ)*(125001:ℝ) ≤ N := by exact_mod_cast (Nat.div_mul_le_self N 125001)
  have pwr := powers hn'
  have mid := theta_le_psi (bottom N:ℕ)
  have nonnegQ := theta_le_psi (N:ℝ)
  have whole := psi_nonneg (N/(125000+1):ℕ)
  have ce := mul_le_mul_of_nonneg_right height_cap (show 0≤psi (N/(125000+1):ℕ)+psi N-theta N by linarith)
  have rel : ((bottom N:ℕ):ℝ)*34≤33*N := by unfold bottom;exact_mod_cast Nat.div_mul_le_self (33*N) 34
  have gap := mul_le_mul_of_nonneg_right ght (show 0≤(N:ℝ)-bottom N from sub_nonneg.mpr (by exact_mod_cast hu))
  have lg := log_nonneg (show 1≤(N:ℝ) by linarith)
  have l2 := log_mul (by norm_num : (2:ℝ)≠0) np.ne'
  have hh := mul_le_mul_of_nonneg_right height_cap (show 0≤2+log (2*N) by rw [l2];linarith [log_two_gt_d9])
  have rt : (9000000000:ℝ)≤ sqrt N := le_sqrt_of_sq_le (by linarith)
  have logerr := sqrt_error (by linarith : (10000000000:ℝ) ≤ N)
  have sm := mul_nonneg (sub_nonneg.mpr rt) lg
  change _ < theta N-theta (bottom N)
  rw [l2] at hh base
  norm_num only [Nat.reduceAdd] at body base tail ce whole div
  nlinarith [log_two_lt_d9]

theorem count_from_mass {N : ℕ} (hN : 1 < N) (mass : 0.0127*(N:ℝ)<theta N-theta (33*N/34:ℕ)) :
    0.0127*(N:ℝ)/log N < ((Ioc (33*N/34) N).filter Nat.Prime).card := by
  let M:=33*N/34
  have hm : M≤N := by dsimp [M];omega
  have eq := sum_Ioc_consecutive (fun d => if d.Prime then log (d:ℝ) else 0) (Nat.zero_le M) hm
  simp only [←sum_filter] at eq
  simp only [theta,Nat.floor_natCast] at mass
  change 0.0127*(N:ℝ)<_-(∑ d∈(Ioc 0 M).filter Nat.Prime,log d) at mass
  rw [←eq,add_sub_cancel_left] at mass
  apply (div_lt_iff₀ (log_pos (by exact_mod_cast hN))).mpr
  calc
    _ < _ := mass
    _ ≤ ∑ _d∈(Ioc M N).filter Nat.Prime,log N := by
      apply sum_le_sum;intro d hd
      obtain ⟨hi,hp⟩ := mem_filter.mp hd
      exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hi).2)
    _ = _ := by simp [M]

end
end Erdos473OrdinaryReduction

end

section

/- Twelve explicit interval-sieve bounds for the quotient shells up to 125000. -/
namespace Erdos473OrdinaryShells
open Real Finset Erdos473LogBounds Erdos473Selberg Erdos473OrdinaryCriterion
noncomputable section

def deci (m : ℕ) : ℕ :=
  let n := m*(m+1)
  if n≤1 then 25 else if n≤10 then 26 else if n≤100 then 28 else if n≤1000 then 30
  else if n≤10000 then 32 else if n≤100000 then 35 else if n≤1000000 then 38
  else if n≤10000000 then 42 else if n≤100000000 then 46 else if n≤1000000000 then 52
  else if n≤10000000000 then 59 else 68

lemma log_ten : log 10 ≤ 2.31 := by
  rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_d9,log_five_lt_d9]

lemma envelope_band {n den : ℝ} (hn : 0<n) (dp : 0<den) (hH : 45 ≤ log n) (k : ℕ) (hk : den≤10^k)
    (u C : ℝ) (hu : 1≤u) (u_bound : log (45*(1-2.31*k/45))≤u)
    (beta : 0<(1-2.31*(k:ℝ)/45)) (pos : 0<1/2-u/(45*(1-2.31*(k:ℝ)/45)))
    (cap : 1/((1/2-u/(45*(1-2.31*k/45)))*(1-2.31*k/45))+
        1/(45*(1-2.31*k/45)^2) ≤ C) :
    0<log (n/den)/2-log (log (n/den)) ∧
    1/(log (n/den)/2-log (log (n/den)))+1/(log (n/den))^2≤C/log n := by
  apply envelope hH beta _ hu u_bound pos cap
  have dh := log_le_log dp hk
  rw [log_pow] at dh
  rw [log_div hn.ne' dp.ne']
  nlinarith [mul_le_mul_of_nonneg_left log_ten (Nat.cast_nonneg k : (0:ℝ)≤k),
    mul_nonneg (sub_nonneg.mpr hH) (Nat.cast_nonneg k : (0:ℝ)≤k)]

set_option maxHeartbeats 4000000 in
lemma explicit_envelopes {n : ℝ} (hn : 0<n) (hH : 45≤log n) {m : ℕ}
    (hm : 1≤ m) (hu : m≤125000) :
    let den:ℝ := m*(m+1)
    let t := log (n/den)
    0<t/2-log t ∧ 1/(t/2-log t)+1/t^2≤((deci m:ℝ)/10)/log n := by
  dsimp only
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0< m by omega)
  have dp : 0<(m:ℝ)*(m+1) := by positivity
  have un : m*(m+1)≤10^11 := by
    have := Nat.mul_le_mul hu (show m+1≤125001 by omega)
    omega
  have one (k : ℕ) (h : m*(m+1) ≤ 10^k) (C u : ℝ)
      (u_bound : log (45*(1-2.31*k/45))≤u) (hu' : 1≤u)
      (b : 0<(1-2.31*(k:ℝ)/45)) (p : 0<1/2-u/(45*(1-2.31*(k:ℝ)/45)))
      (c : 1/((1/2-u/(45*(1-2.31*k/45)))*(1-2.31*k/45))+1/(45*(1-2.31*k/45)^2)≤C) :=
    envelope_band hn dp hH k (by exact_mod_cast h) u C hu' u_bound b p c
  unfold deci
  dsimp only
  split
  · rename_i h0
    exact one 0 (by simpa using h0) (25/10) 3.9 (by
      convert (log_constant (c:=45*(1-2.31*(0:ℝ)/45)) (δ:=0.9) 3 (by norm_num) (by norm_num) (by norm_num)) using 1 <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h1
    exact one 1 (by simpa using h1) (26/10) 3.8 (by
      convert (log_constant (c:=45*(1-2.31*(1:ℝ)/45)) (δ:=0.8) 3 (by norm_num) (by norm_num) (by norm_num)) using 1 <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h2
    exact one 2 (by simpa using h2) (28/10) 3.7 (by
      convert (log_constant (c:=45*(1-2.31*(2:ℝ)/45)) (δ:=0.7) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h3
    exact one 3 (by simpa using h3) (30/10) 3.7 (by
      convert (log_constant (c:=45*(1-2.31*(3:ℝ)/45)) (δ:=0.7) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h4
    exact one 4 (by simpa using h4) (32/10) 3.6 (by
      convert (log_constant (c:=45*(1-2.31*(4:ℝ)/45)) (δ:=0.6) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h5
    exact one 5 (by simpa using h5) (35/10) 3.6 (by
      convert (log_constant (c:=45*(1-2.31*(5:ℝ)/45)) (δ:=0.6) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h6
    exact one 6 (by simpa using h6) (38/10) 3.5 (by
      convert (log_constant (c:=45*(1-2.31*(6:ℝ)/45)) (δ:=0.5) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h7
    exact one 7 (by simpa using h7) (42/10) 3.4 (by
      convert (log_constant (c:=45*(1-2.31*(7:ℝ)/45)) (δ:=0.4) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h8
    exact one 8 (by simpa using h8) (46/10) 3.3 (by
      convert (log_constant (c:=45*(1-2.31*(8:ℝ)/45)) (δ:=0.3) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h9
    exact one 9 (by simpa using h9) (52/10) 3.2 (by
      convert (log_constant (c:=45*(1-2.31*(9:ℝ)/45)) (δ:=0.2) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · rename_i h10
    exact one 10 (by simpa using h10) (59/10) 3.1 (by
      convert (log_constant (c:=45*(1-2.31*(10:ℝ)/45)) (δ:=0.1) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact one 11 un (68/10) 3.0 (by
      convert (log_constant (c:=45*(1-2.31*(11:ℝ)/45)) (δ:=0.0) 3 (by norm_num) (by norm_num) (by norm_num)) using 1; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem shell_bound {N m : ℕ} (hn : 90953418231753380142≤N) (hm : m∈Icc 1 125000) :
    (∑ p∈shell N m,log p) ≤ ((deci m:ℝ)/10)*(N:ℝ)/(m*(m+1)) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hn' : (90953418231753380142:ℝ)≤N := by exact_mod_cast hn
  have hH := checked_range_log hn'
  have hp : (0:ℝ)<N := by linarith
  have hlog : 0<log N := by linarith
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0< m by omega)
  let x := (N:ℝ)/(m+1)
  let y := (N:ℝ)/m
  let den := (m:ℝ)*(m+1)
  have dp : 0<den := by dsimp [den];positivity
  have xy : y-x=(N:ℝ)/den := by dsimp [x,y,den];field_simp;ring
  have hxy : x<y := sub_pos.mp (xy ▸ div_pos hp dp)
  have ub : den≤10^11 := by
    dsimp [den]
    have v := Nat.mul_le_mul hu (show m+1≤125001 by omega)
    exact_mod_cast (show m*(m+1) ≤ 10^11 by omega)
  have v := log_le_log dp ub
  rw [log_pow] at v
  norm_num only [Nat.cast_ofNat] at v
  have hlv : 1≤log (y-x) := by rw [xy,log_div hp.ne' dp.ne'];nlinarith [log_ten]
  have hroot : sqrt (y-x) ≤ x := by
    dsimp [x]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [xy]
    dsimp [den]
    field_simp
    have mo : (1:ℝ) ≤ m := by exact_mod_cast hl
    nlinarith [mul_nonneg (show 0≤(N:ℝ)-2 by linarith) mp.le]
  have env := explicit_envelopes hp hH hl hu
  change _ ∧ _ ≤ ((deci m:ℝ)/10)/log N at env
  have count := interval_prime_envelope (H:=log N) (q:=1) 0 hxy (by decide)
    (by simpa using hroot) (by simpa using hlv) (by simpa [xy,den] using env)
  have fx : ⌊x⌋₊=N/(m+1) := by dsimp [x];rw [←Nat.cast_add_one,Nat.floor_div_natCast,Nat.floor_natCast]
  have fy : ⌊y⌋₊=N/m := by dsimp [y];rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [fx,fy,xy] at count
  have mod1 (p : ℕ) : Nat.ModEq 1 p 0 := Nat.mod_one p
  simp only [mod1, true_and,Nat.totient_one,Nat.cast_one,one_mul] at count
  have c := mul_le_mul_of_nonneg_right count hlog.le
  calc
    _ ≤ ∑ _d∈shell N m,log N := by
      apply sum_le_sum;intro d hd
      obtain ⟨hi,pr⟩ := mem_filter.mp hd
      exact log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast (mem_Ioc.mp hi).2.trans (Nat.div_le_self ..))
    _ = (shell N m).card*log N := by simp
    _ ≤ _ := c.trans_eq (by dsimp [den]; field_simp)
end
end Erdos473OrdinaryShells

end
