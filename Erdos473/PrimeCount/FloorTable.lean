module

public import Erdos473.PrimeCount.Factorial

/-!
# A packed table of floor sums

The 900 integer coefficients define a balanced factorial ratio. Summation by parts and
finite geometric series encode its floor sums in base `2^24`. Two slices of this table
suffice to calculate each group of consecutive terms in the weighted sum.
-/

@[expose] public section

section

/- Pack a complete divisor-sum table in integer digits and certify it by geometric series. -/
namespace Erdos473Pack
open Finset

def pack (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n * B^n+pack B f n

lemma pack_eq (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : pack B f n=∑ i∈range n,f i*B^i := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp [pack,ih,sum_range_succ,add_comm]

lemma pack_lt {B : ℕ} (_hB : 1<B) {f : ℕ → ℕ} {n : ℕ} (h : ∀ i<n,f i<B) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have up := h n (Nat.lt_succ_self _)
    have low := ih (fun i hi => h i (by omega))
    rw [pack,pow_succ]
    nlinarith [Nat.mul_le_mul_right (B^n) (show f n+1≤B by omega)]

lemma pack_digit {B : ℕ} (hB : 1<B) {f : ℕ → ℕ} {n i : ℕ} (hi : i<n) (hf : ∀ k<n,f k<B) :
    (pack B f n/B^i)%B=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have bp : 0<B := by omega
    by_cases eq : i=n
    · subst i
      rw [pack,Nat.mul_comm (f n) (B^n),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (pack_lt hB (fun j hj =>hf j (by omega))),
        Nat.add_zero,Nat.mod_eq_of_lt (hf n (by omega))]
    · have lt : i<n := by omega
      have hn : n=i+((n-i-1)+1) := by omega
      rw [pack,show f n*B^n=B^i*(f n * B^(n-i-1)*B) by rw [show B^n=B^i*B^((n-i-1)+1) by rw [←pow_add,←hn],pow_succ];ring,
        Nat.mul_add_div (by positivity),Nat.mul_add_mod_self_right,ih lt (fun j hj =>hf j (by omega))]

def series (B j n : ℕ) := (B^(j*n)-1)/(B^j-1)

lemma series_eq {B j : ℕ} (hb : 1<B) (hj : 0<j) (n : ℕ) :
    series B j n=∑ t∈range n,B^(j*t) := by
  unfold series
  have one : 1<B^j := Nat.one_lt_pow hj.ne' hb
  simpa only [←pow_mul] using (Nat.geomSum_eq one n).symm

lemma multiples {B j : ℕ} (hb : 1<B) (hj : 0<j) (T : ℕ) :
    (∑ n∈range (T+1),if 0<n ∧ j∣n then (B:ℤ)^n else 0) =
       (series B j (T/j+1):ℤ)-1 := by
  have eqS : ((Icc 1 (T/j)).image (fun i=>i*j)) =
      (range (T+1)).filter (fun n=>0<n ∧ j∣n) := by
    ext n
    simp only [mem_image,mem_Icc,mem_filter,mem_range]
    constructor
    · rintro ⟨k,⟨kl,ku⟩,rfl⟩
      exact ⟨by have := (Nat.le_div_iff_mul_le hj).mp ku;omega, Nat.mul_pos kl hj, dvd_mul_left _ _⟩
    · rintro ⟨le,np,dvd⟩
      exact ⟨n/j,⟨(Nat.one_le_div_iff hj).mpr (Nat.le_of_dvd np dvd),Nat.div_le_div_right (by omega)⟩,
        Nat.div_mul_cancel dvd⟩
  rw [←sum_filter,←eqS,sum_image (fun i _ i' _ h => Nat.eq_of_mul_eq_mul_right hj h),series_eq hb hj,
    Nat.cast_sum]
  simp only [Nat.cast_pow]
  have sp := sum_eq_sum_Ico_succ_bot (show (0:ℕ)<T/j+1 from Nat.succ_pos _) (fun i=> (B:ℤ)^(j*i))
  rw [←range_eq_Ico] at sp
  simp only [Nat.mul_zero,pow_zero,zero_add] at sp
  rw [sp]
  rw [show Icc 1 (T/j)=Ico 1 (T/j+1) by ext i; simp]
  simp only [Nat.mul_comm];ring

def explicit (B O K T : ℕ) (b : ℕ → ℤ) : ℤ :=
  O*(series B 1 (T+1):ℤ) + ∑ j∈Icc 1 K,b j*((series B j (T/j+1):ℤ)-1)

def delta (K : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ :=
   ∑ j∈Icc 1 K,if 0<n ∧ j∣n then b j else 0

lemma explicit_eq {B : ℕ} (hb : 1<B) (O K T : ℕ) (b : ℕ → ℤ) :
    explicit B O K T b = ∑ n∈range (T+1),((O:ℤ)+delta K b n)*(B:ℤ)^n := by
  unfold explicit delta
  simp only [add_mul,sum_add_distrib,←mul_sum]
  congr 1
  · congr 1
    rw [series_eq hb (by decide),Nat.cast_sum]
    simp only [one_mul,Nat.cast_pow]
  · simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro j hj
    rw [←multiples hb (mem_Icc.mp hj).1,mul_sum]
    apply sum_congr rfl;intro n _
    split_ifs <;> simp

end Erdos473Pack

end

section

/- Integer quantities in the quotient-shell certificate. -/
namespace Erdos473FloorScan
open Finset
def total (K : ℕ) (b : ℕ → ℤ) (m : ℕ) : ℤ := ∑ j∈Icc 1 K,b j*(m/j:ℕ)

def deci (m : ℕ) : ℕ :=
  let n := m*(m+1)
  if n≤1 then 25 else if n≤10 then 26 else if n≤100 then 28 else if n≤1000 then 30
  else if n≤10000 then 32 else if n≤100000 then 35 else if n≤1000000 then 38
  else if n≤10000000 then 42 else if n≤100000000 then 46 else if n≤1000000000 then 52
  else if n≤10000000000 then 59 else 68

def D : ℕ := 10000
def extend (m : ℕ) (e : ℤ) : ℤ := e + if m=0 then (D:ℤ) else 0
def row (_m : ℕ) (a l r : ℤ) : ℕ := (a-min l r).toNat
def credit (m h : ℕ) : ℕ := h*deci m*100000000/(10*m*(m+1))+1
def point (K : ℕ) (b : ℕ → ℤ) (m : ℕ) : ℕ :=
  let u := 33*m/34
  let v := (33*(m+1)-1)/34
  credit m (row m (total K b m) (extend u (total K b u)) (extend v (total K b v)))


end Erdos473FloorScan

end

section

/- Coefficients of a balanced factorial ratio and its elementary estimates. -/
namespace Erdos473RatioCoefficients
open Finset Real Erdos473Balanced
set_option maxRecDepth 6000
set_option maxHeartbeats 0

def K : ℕ := 900
def D : ℕ := 10000
def packed : ℕ := 0x27114e209c4138827104e209c4138827104e209c4138827104e209c4138827104e209c4138827104e229c45387a7104e209c3d38827104e229c45388a7104e209c45388a7104e1e9c45387a7104e1e9c45387a7104e209c3d387a7104e229c41388a7104e209c4138827104e249c4938827104e1c9c4938827104e249c3938827104e249c3938727104e1c9c3938827104e1c9c3938727104e209c4938927104e249c3938927104e1c9c4138727104e269c35386a7104e269c4d38827104e269c4d386a7104e1a9c4d389a7104e269c35389a7104e1a9c35389a7104e209c35389a7104e269c4d38627104e209c4138627104e289c5138627104e289c5138827104e289c3138627104e189c5138627104e289c3138a27104e189c4138a27104e209c5538aa7104e169c2d385a7104e169c4138aa7104e209c55385a7104e2a9c2d38827104e169c4138827104e2a9c4138b27104e149c5938b27104e149c5938b27104e209c2938527104e2c9c5938527104e2c9c4138527104e2c9c5938b27104e2e9c5d38827104e129c5d38ba7104e2e9c4138ba7104e129c2538ba7104e2e9c25384a7104e209c5d384a7104e309c2138c27104e309c4138427104e109c6138427104e109c2138827104e309c2138427104e109c4138ca7104e0e9c1d383a7104e0e9c1d383a7104e209c1d38827104e329c6538ca7104e0e9c4138d27104e0c9c6938827104e349c6938827104e0c9c1938327104e0c9c6938327104e369c15382a7104e0a9c1538827104e209c15382a7104e0a9c1538da7104e0a9c4138227104e389c1138e27104e089c7138827104e389c1138e27104e389c4138227104e209c0d38ea7104e069c75381a7104e209c7538ea7104e069c75381a7104e3c9c4138127104e049c7938f27104e3c9c4138827104e049c7938f27104e3e9c7d380a7104e209c7d38fa7104e3e9c0538fa7104e209c0138827104e409c8138827104e009c4138027104e409c0139027104e429c8538827104e429c8537fa7104e209bfd390a7104dfc9c8939127104dfc9bf939127104e209bf939127104dfa9c41391a7104dfa9c41391a7104dfa9c8d391a7104df89c9138827104e209bf139227104e489bf139227104df69c9537da7104df69c9537da7104e209c9537d27104df49c9939327104e4c9c4137d27104e4c9c9939327104df29be538827104df29be5393a7104df29be537ca7104df29be537ca7104e4e9be538827104e209ca137c27104df09be139427104e509c4139427104e509be137c27104e529bdd38827104e529bdd37ba7104dee9ca537ba7104e529ca5394a7104e549ca937b27104e209ca937b27104dec9ca939527104dec9c41395a7104e209bd537aa7104e569bd538827104dea9bd5395a7104e209cb138827104de89cb137a27104e589bd137a27104e209c41379a7104de69cb5379a7104e209c41396a7104e5a9c4137927104e5c9cb938827104de49cb939727104e5e9cbd38827104e5e9bc5397a7104e5e9bc537827104e209cc137827104de09bc139827104dde9c41398a7104e629cc5398a7104e629cc938827104e649c4137727104e649bb938827104e669bb5376a7104dda9bb537627104e209cd137627104e209cd1375a7104dd69c41375a7104e6a9ba939b27104dd49cd938827104e6e9ba5374a7104dd29cdd39c27104dd09c4139c27104e709b9d38827104e209c41373a7104dcc9b9939d27104e769c41372a7104dca9b9537227104dc89cf138827104dc69b8d39ea7104e7c9cf939f27104e7e9cfd39fa7104dc29d013a027104e209d053a0a7104e829d093a127104dbc9c4136ea7104dba9d1136e27104db89b6d38827104e8a9b693a327104e8e9b6536ca7104db09d213a427104e209b5d36b27104e209b5538827104da89d31369a7104da69c413a727104e9e9d3d36827104ea29b3d38827104d9c9c41366a7104e209d513aaa7104eac9d593aba7104d909b21363a7104e209d6d3ada7104d889b0d3af27104d829c4138827104ec29d8938827104ec89d9538827104ece9ae135c27104ed49ad535a27104d669db9358a7104d5e9ab9356a7104e209c41354a7104ef29de93be27104efc9c4135027104f069e113c327104d309e2938827104d229a413c927104e209e5d343a7104d069a053d0a7104cf699e13d527104e209ec533627104cce9ef13dfa7104f8c9c41329a7104fa89c4138827104c769fa538827104c4e988930e27105020a05d3012710505ca0d941fa7104b9a970d2dba7104e20a24538827104abaa35d47627104a049c4126227105356a769207a7104706abe1388271042f6b64cfa0271034164e227102710
def z (j : ℕ) : ℤ :=
  if j ≤ K then (((packed >>> (15*j))%32768:ℕ):ℤ) - 10000 else 0
def coeff (j : ℕ) : ℤ := z j*j
noncomputable def b (j : ℕ) : ℝ := (coeff j:ℝ)/D
def S := Icc 1 K
lemma coeff_zero (j : ℕ) (hj : K<j) : coeff j=0 := by simp [coeff,z,not_le.mpr hj]
lemma balance_int : (∑ j∈S,z j)=0 := by decide +kernel
lemma height_int : (∑ j∈S,|coeff j|) ≤ (412*10000:ℤ) := by decide +kernel
lemma growth_int : 27^D*(∏ j∈S,j^(z j).toNat) ≤ 10^D*(∏ j∈S,j^(-z j).toNat) := by decide +kernel
lemma b_div {j : ℕ} (hj : j∈S) : b j/j = (z j:ℝ)/D := by
  have jp : (0:ℝ)<j := by exact_mod_cast (mem_Icc.mp hj).1
  simp only [b,coeff,Int.cast_mul,Int.cast_natCast]
  field_simp
lemma balance : ∑ j∈S,b j/j=0 := by
  calc
    _ = ∑ j∈S,(z j:ℝ)/D := sum_congr rfl fun _ hj => b_div hj
    _ = _ := by rw [←sum_div,←Int.cast_sum,balance_int];simp
lemma height_le : height S b ≤ 412 := by
  have t : (∑ j∈S,|(coeff j:ℝ)|) ≤ 412*10000 := by
    exact_mod_cast height_int
  simp only [height,b,abs_div, abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ)≤D),←sum_div]
  rw [D,Nat.cast_ofNat]
  linarith
lemma growth_ge : 0.99 ≤ growth S b := by
  have jp (j : ℕ) (hj : j∈S) : (0:ℝ)<j := by exact_mod_cast (mem_Icc.mp hj).1
  have posZ (f : ℕ → ℕ) : (0:ℝ)<∏ j∈S,(j:ℝ)^(f j) := prod_pos (fun j hj => pow_pos (jp j hj) _)
  have gr : (27:ℝ)^D*(∏ j∈S,(j:ℝ)^(z j).toNat) ≤ 10^D*(∏ j∈S,(j:ℝ)^(-z j).toNat) := by exact_mod_cast growth_int
  have lg := log_le_log (mul_pos (by positivity) (posZ _)) gr
  rw [log_mul (by positivity) (posZ _).ne',log_mul (by positivity) (posZ _).ne',log_pow,log_pow,
    log_prod (fun j hj => (pow_pos (jp j hj) _).ne'),log_prod (fun j hj => (pow_pos (jp j hj) _).ne')] at lg
  simp only [log_pow] at lg
  have lc : 0.99 ≤ log 27-log 10 := by
    rw [show (27:ℝ)=3^3 by norm_num,log_pow,show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9,log_five_lt_d9,log_three_gt_d9]
  have eq : (∑ j∈S,(↑(-z j).toNat:ℝ)*log j)-(∑ j∈S,(↑(z j).toNat:ℝ)*log j) =
      -(∑ j∈S,(z j:ℝ)*log j) := by
    rw [←sum_sub_distrib,←sum_neg_distrib]
    apply sum_congr rfl;intro j _
    have h : ((-z j).toNat:ℤ)-(z j).toNat = -(z j) := by omega
    have h' : ((-z j).toNat:ℝ)-(z j).toNat = -(z j:ℝ) := by exact_mod_cast h
    rw [←sub_mul,h',neg_mul]
  have gr' : growth S b = -(∑ j∈S,(z j:ℝ)*log j)/D := by
    rw [growth,neg_div,sum_div]
    congr 1
    apply sum_congr rfl;intro j hj
    calc
      _ = (b j/j)*log j := by ring
      _ = _ := by rw [b_div hj];ring
  rw [gr',D,Nat.cast_ofNat]
  norm_num [D] at lg
  linarith [eq]
end Erdos473RatioCoefficients

end

section

/- Packed values of a finite floor sum certified by geometric series and summation by parts. -/
namespace Erdos473PackedFloor
open Finset Erdos473Pack Erdos473FloorScan
lemma next_delta (K : ℕ) (b : ℕ → ℤ) (n : ℕ) :
    total K b (n+1)=total K b n+delta K b (n+1) := by
  unfold total delta
  simp only [Nat.succ_div,Nat.cast_add,mul_add,sum_add_distrib,Nat.succ_pos,true_and]
  congr 1
  apply sum_congr rfl;intro j _
  split_ifs <;> simp_all

lemma telescopes (B K T : ℕ) (b : ℕ → ℤ) :
    ((B:ℤ)-1)*(∑ i∈range (T+1),total K b i*(B:ℤ)^i) =
      (B:ℤ)^(T+1)*total K b T - ∑ i∈range (T+1),delta K b i*(B:ℤ)^i := by
  induction T with
  | zero => simp [total,delta]
  | succ T ih =>
    rw [sum_range_succ (f:=fun i => total K b i * (B:ℤ)^i),
       sum_range_succ (f:=fun i => delta K b i*(B:ℤ)^i),mul_add,ih,
       next_delta K b T,pow_succ (B:ℤ) (T+1)]
    ring

def encoded (B O K T : ℕ) (b : ℕ → ℤ) : ℤ :=
    O*(series B 1 (T+1):ℤ) +
       ((B:ℤ)^(T+1)*total K b T - explicit B 0 K T b)/(B-1:ℤ)

lemma encoded_eq {B : ℕ} (hb : 1<B) (O K T : ℕ) (b : ℕ → ℤ)
    (cap : ∀ i≤T,0≤(O:ℤ)+total K b i) :
    encoded B O K T b = (pack B (fun i=>((O:ℤ)+total K b i).toNat) (T+1):ℕ) := by
  rw [encoded, pack_eq,Nat.cast_sum,explicit_eq hb]
  simp only [Nat.cast_zero,zero_add]
  rw [←telescopes B K T b,Int.mul_ediv_cancel_left _ (by omega : (B:ℤ)-1≠0),series_eq hb (by decide),Nat.cast_sum]
  simp only [one_mul,Nat.cast_pow,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i hi
  have pos := cap i (by have := mem_range.mp hi;omega)
  simp [Int.toNat_of_nonneg pos];ring

def bits : ℕ := 24
def radix : ℕ := 2^bits
def offset : ℕ := 8388608
open Erdos473RatioCoefficients

lemma floor_cap (m : ℕ) : |total K coeff m| ≤ 412*10000 := by
  have terms : total K coeff m= -(∑ j∈S,z j*(m%j:ℕ)) := by
    have add : (total K coeff m)+(∑ j∈S,z j*(m%j:ℕ))=(∑ j∈S,z j)*m := by
      rw [total,show Icc 1 K=S by rfl,←sum_add_distrib,sum_mul]
      apply sum_congr rfl;intro j _
      have h : ((m%j:ℕ):ℤ)+(j:ℤ)*(m/j:ℕ)=m := by exact_mod_cast Nat.mod_add_div m j
      unfold coeff
      linear_combination (z j)*h
    rw [balance_int,zero_mul] at add
    omega
  rw [terms,abs_neg]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ height_int
  apply sum_le_sum;intro j hj
  have jp : 0<j := (mem_Icc.mp hj).1
  simp only [coeff,abs_mul,Int.abs_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt m jp).le) (abs_nonneg _)

lemma cap (i : ℕ) : 0≤(offset:ℤ)+total K coeff i ∧ (offset:ℤ)+total K coeff i<radix := by
  have h := abs_le.mp (floor_cap i)
  norm_num [offset,radix,bits];omega

def table : ℕ := (encoded radix offset K 125000 coeff).toNat
lemma table_checked : table = (encoded radix offset K 125000 coeff).toNat := rfl

def digitAt (t m : ℕ) : ℤ := (((t >>> (bits*m))%radix:ℕ):ℤ)-offset
def val (m : ℕ) : ℤ := digitAt table m
lemma val_correct {m : ℕ} (hm : m≤125000) : val m = total K coeff m := by
  have pe := encoded_eq (B:=radix) (by decide) offset K 125000 coeff (fun i _ =>(cap i).1)
  have dp := pack_digit (B:=radix) (f:=fun i=>((offset:ℤ)+total K coeff i).toNat) (by decide)
    (show m<125000+1 by omega) (by
      intro i _
      exact_mod_cast (by simpa only [Int.toNat_of_nonneg (cap i).1] using (cap i).2 :
        ((((offset:ℤ)+total K coeff i).toNat:ℕ):ℤ)<radix))
  unfold val digitAt
  rw [table_checked,pe,Int.toNat_natCast,Nat.shiftRight_eq_div_pow,show 2^(bits*m)=radix^m by simp [radix,pow_mul],
    dp,Int.toNat_of_nonneg (cap m).1,add_sub_cancel_left]

def scoreWith (f : ℕ → ℤ) (m : ℕ) :=
  let u:=33*m/34
  let v:=(33*(m+1)-1)/34
  credit m (row m (f m) (extend u (f u)) (extend v (f v)))

def pointAt (t m : ℕ) := scoreWith (digitAt t) m
def pointFast (m : ℕ) := scoreWith val m
lemma point_fast_eq {m : ℕ} (hm : m≤125000) : pointFast m=point K coeff m := by
  simp only [pointFast,scoreWith,point,val_correct hm,val_correct (by omega : 33*m/34≤125000),
    val_correct (by omega : (33*(m+1)-1)/34≤125000)]

lemma pointAt_table : pointAt table = pointFast := rfl

end Erdos473PackedFloor

end

section

namespace Erdos473GroupedSum
open Finset

def accumulate (f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k+1, acc => accumulate f m k (acc+f (m+k))

lemma accumulate_sum (f : ℕ → ℕ) (m k acc : ℕ) :
    accumulate f m k acc = acc+∑ j∈Ico m (m+k),f j := by
  induction k generalizing acc with
  | zero => simp [accumulate]
  | succ k ih =>
    rw [accumulate,ih,show m+(k+1)=m+k+1 by omega,sum_Ico_succ_top (by omega : m ≤ m+k)]
    ac_rfl

def cumulative (f : ℕ → ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cumulative f w k+accumulate f (1+w*k) w 0

lemma cumulative_eq (f : ℕ → ℕ) (w k : ℕ) :
    cumulative f w k = ∑ m∈Ico 1 (1+w*k),f m := by
  induction k with
  | zero => simp [cumulative]
  | succ k ih =>
    rw [cumulative,ih,accumulate_sum,zero_add]
    have x := sum_Ico_consecutive f (Nat.le_add_right 1 _) (Nat.le_add_right (1+w*k) w)
    simpa only [Nat.mul_succ,←Nat.add_assoc] using x

end Erdos473GroupedSum

end

section

/- Evaluate one thousand consecutive shell costs from two bounded slices of the digit table. -/
namespace Erdos473PackedCredit
open Finset Erdos473PackedFloor Erdos473FloorScan Erdos473RatioCoefficients

def slice (x a w : ℕ) := (x >>> (bits*a)) % radix^w
def digit (x b : ℕ) : ℤ := (((x >>> (bits*b))%radix:ℕ):ℤ)-offset

lemma lookup (x a b w : ℕ) (hb : b<w) :
    digit (slice x a w) b = digit x (a+b) := by
  have dp (k : ℕ) : 2^(bits*k)=radix^k := by simp [radix,pow_mul]
  have ex : radix^w=radix^b*radix^(w-b) := by rw [←pow_add,show b+(w-b)=w by omega]
  have dvd : radix ∣ radix^(w-b) := dvd_pow_self _ (by omega)
  simp only [digit,slice,Nat.shiftRight_eq_div_pow,dp,ex,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ dvd,Nat.div_div_eq_div_mul,pow_add]

def localPoint (a base full lower i : ℕ) :=
  let m := a+i
  let u := 33*m/34
  let v := (33*(m+1)-1)/34
  credit m (row m (digit full i) (extend u (digit lower (u-base))) (extend v (digit lower (v-base))))

lemma local_correct (a i : ℕ) (hi : i<1000) :
    localPoint a (33*a/34) (slice table a 1001) (slice table (33*a/34) 1001) i=pointFast (a+i) := by
  let b := 33*a/34
  let u := 33*(a+i)/34
  let v := (33*(a+i+1)-1)/34
  have hu : b≤u ∧ u-b<1001 := by dsimp [b,u];omega
  have hv : b≤v ∧ v-b<1001 := by dsimp [b,v];omega
  change credit _ (row _ (digit (slice table a 1001) i)
    (extend u (digit (slice table b 1001) (u-b))) (extend v (digit (slice table b 1001) (v-b))))=_
  rw [lookup _ _ _ _ (by omega),lookup _ _ _ _ hu.2,lookup _ _ _ _ hv.2,
    Nat.add_sub_of_le hu.1,Nat.add_sub_of_le hv.1]
  rfl

def forceNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => f (n+1)

lemma forceNat_eq (f : ℕ → ℕ) (n : ℕ) : forceNat f n = f n := by cases n <;> rfl

def slicedBlock (t a : ℕ) : ℕ :=
  let b := 33*a/34
  forceNat (fun full => forceNat (fun lower =>
    Erdos473GroupedSum.accumulate (localPoint a b full lower) 0 1000 0)
    (slice t b 1001)) (slice t a 1001)

lemma shift_acc (f g : ℕ → ℕ) (a k : ℕ) :
    (∀ i<k, f i = g (a+i)) → ∀ z,
    Erdos473GroupedSum.accumulate f 0 k z = Erdos473GroupedSum.accumulate g a k z := by
  induction k with
  | zero => intro h z; rfl
  | succ k ih =>
    intro h z
    simp only [Erdos473GroupedSum.accumulate,Nat.zero_add,h k (Nat.lt_succ_self k)]
    exact ih (fun i hi => h i (by omega)) _

lemma slicedBlock_eq (a : ℕ) : slicedBlock table a =
    Erdos473GroupedSum.accumulate pointFast a 1000 0 := by
  simp only [slicedBlock,forceNat_eq]
  exact shift_acc _ _ a 1000 (local_correct a) 0

abbrev cumulative := Erdos473GroupedSum.cumulative pointFast 1000

def portion (t a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => portion t a k + slicedBlock t (1+1000*(a+k))

lemma split_total (a k : ℕ) : cumulative (a+k) = cumulative a + portion table a k := by
  induction k with
  | zero => simp [portion]
  | succ k ih =>
    rw [Nat.add_succ,show cumulative ((a+k)+1) = cumulative (a+k) +
      Erdos473GroupedSum.accumulate pointFast (1+1000*(a+k)) 1000 0 by rfl,
      portion,slicedBlock_eq,ih,Nat.add_assoc]

def group (a k : ℕ) := forceNat (fun t => portion t a k) table

lemma split_group (a k : ℕ) : cumulative (a+k) = cumulative a + group a k := by
  rw [group,forceNat_eq,split_total]

theorem c0 : cumulative 0 = 0 := rfl
end Erdos473PackedCredit

end
