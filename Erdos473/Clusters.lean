module

public import Erdos473.Paths
public import Erdos473.Sieve

/-! Prime clusters supplying the expansion and contraction steps at large orders. -/

@[expose] public section

section

/- Explicit scales for the matching transfer on a near-dyadic prime interval. -/

namespace Erdos473TripleConstants

open Real

abbrev C : ℝ := 1000000

noncomputable def gap (H : ℝ) : ℕ := ⌈0.368*C*H^2⌉₊
noncomputable def width (H : ℝ) : ℕ := ⌊1.31*C*H^3⌋₊

/-- At a bucket of width 1.31 C H³ the available prime density beats the
cost of sieving one short interval for each dyadic annulus. -/
lemma scales {H : ℝ} (hh : 45≤H) :
    ∃ j : ℕ, ∃ z : ℝ, 1<z ∧ z≤16*H ∧ width H < 2^j*gap H ∧
      ((j:ℝ)+1)*((gap H:ℝ)/log z+z^2) < 0.558*C*H^2 := by
  let L := log (16*H)
  let z := exp (0.97*L)
  let j := ⌈log (3.6*H)/log 2⌉₊
  have lh : 0<L := log_pos (by linarith)
  have logz : log z=0.97*L := log_exp _
  have ez : 1<z := (one_lt_exp_iff).mpr (by dsimp [L] at *; linarith)
  have eL : exp L=16*H := exp_log (by linarith)
  have zle : z≤16*H := by rw [←eL]; apply exp_le_exp.mpr; linarith
  have gaplo : 0.368*C*H^2 ≤ (gap H:ℝ) := Nat.le_ceil _
  have gaphi : (gap H:ℝ) ≤ 0.368001*C*H^2 := by
    have h := Nat.ceil_lt_add_one (show 0≤0.368*C*H^2 by dsimp [C]; positivity)
    change (⌈0.368*C*H^2⌉₊:ℝ) ≤ _
    dsimp [C] at *; nlinarith [sq_nonneg (H-1)]
  have wle : (width H:ℝ) ≤ 1.31*C*H^3 := Nat.floor_le (by positivity)
  have lg : 0<log 2 := log_pos (by norm_num)
  have lg' : 0.69<log 2 := by linarith [log_two_gt_d9]
  have arg : 0<log (3.6*H) := log_pos (by linarith)
  have jlo := (div_le_iff₀ lg).mp (Nat.le_ceil (log (3.6*H)/log 2))
  have jhi := Nat.ceil_lt_add_one (div_nonneg arg.le lg.le)
  have jhi' : ((j:ℝ)+1)*log 2 ≤ L := by
    have h₁ : ((j:ℝ)+1)*log 2 < log (3.6*H)+2*log 2 := by
      have h := (lt_div_iff₀ lg).mp (show (j:ℝ)-1 < log (3.6*H)/log 2 by dsimp [j]; linarith)
      linarith
    have h₂ : log (3.6*H)+2*log 2 ≤ L := by
      rw [show 2*log 2=log (2*2) by rw [log_mul (by norm_num) (by norm_num)]; ring,
          ←log_mul (by linarith) (by norm_num)]
      apply log_le_log (by positivity)
      norm_num; linarith
    exact h₁.le.trans h₂
  have powj : 3.6*H ≤ (2:ℝ)^j := by
    apply (log_le_log_iff (by linarith) (by positivity)).mp
    rw [log_pow]; exact jlo
  have wlt : (width H:ℝ) < (2:ℝ)^j*(gap H:ℝ) := by
    have h := mul_le_mul powj gaplo (by dsimp [C]; linarith) (by positivity)
    dsimp [C] at h wle ⊢
    have hc : 0<H^3 := by positivity
    nlinarith
  refine ⟨j,z,ez,zle,by exact_mod_cast wlt,?_⟩
  have js : ((j:ℝ)+1)*0.69 ≤ L := by
    have hs : 0≤(j:ℝ)+1 := by positivity
    linarith [mul_le_mul_of_nonneg_left lg'.le hs]
  have main : ((j:ℝ)+1)*((gap H:ℝ)/log z) ≤ 0.551*C*H^2 := by
    rw [logz,mul_div_assoc',div_le_iff₀ (by linarith)]
    have h₁ := mul_le_mul_of_nonneg_left gaphi (show 0≤(j:ℝ)+1 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right js (sq_nonneg H)
    dsimp [C] at *
    nlinarith
  have zz : z^2=exp (1.94*L) := by
    rw [sq,← exp_add]; congr 1; ring
  have ep : exp (0.06*L)*exp (1.94*L)=(16*H)*(16*H) := by
    rw [←exp_add,show 0.06*L+1.94*L=L+L by ring,exp_add,eL]
  have ie := mul_le_mul_of_nonneg_right (add_one_le_exp (0.06*L)) (exp_pos (1.94*L)).le
  have er : L*z^2 ≤ 4267*H^2 := by
    rw [zz]
    rw [ep] at ie
    nlinarith [exp_pos (1.94*L),sq_nonneg H]
  have jsz := mul_le_mul_of_nonneg_right js (sq_nonneg z)
  dsimp [C] at *
  rw [mul_add]
  have sqp : 0<H^2 := by positivity
  nlinarith only [main,er,jsz,sqp]

/-- The upper band may discard a polylogarithmic cap to leave room for ports. -/
lemma power_budget {n H : ℝ} (hn : 90953418231753380142≤n) (hH : H=log (2*n)) :
    45≤H ∧ 1000000000000*H^4≤n := by
  have hp : 0<n := by linarith
  have ht := Erdos473LogBounds.checked_range_log (n:=2*n) (by linarith)
  rw [←hH] at ht
  refine ⟨ht,?_⟩
  have hc : log 1000000000000 ≤ (28:ℝ)+0.1 :=
    Erdos473LogBounds.log_constant 28 (by norm_num) (by norm_num) (by norm_num)
  have eq : H=log 2+log n := by rw [hH,log_mul (by norm_num) hp.ne']
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_mul (by norm_num) (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  have hv := Erdos473LogBounds.log_log_bound ht
  have lt₂ : log (2:ℝ)<1 := by linarith [log_two_lt_d9]
  linarith

end Erdos473TripleConstants

end

section

/- A dense set of ordinary primes contains an oriented three-prime pattern.
If it has no such pattern, partition by distance from its largest element
into dyadic annuli. The occupied part of each annulus is short. -/

namespace Erdos473TripleSupply

open Real Finset

def Pattern (A : Finset ℕ) (D : ℕ) : Prop :=
  ∃ p∈A, ∃ q∈A, ∃ r∈A, p<q ∧ q<r ∧ D≤q-p ∧ q-p≤r-q

def near (A : Finset ℕ) (r t : ℕ) := A.filter (fun p => r-p<t)

/-- In the absence of a pattern, every annulus costs at most one short cell. -/
theorem annuli {A : Finset ℕ} {r D : ℕ} (hr : r∈A) (top : ∀ p∈A, p≤r)
    (hd : 0<D) (none : ¬ Pattern A D) {U : ℝ}
    (cap : ∀ S ⊆ A, (∀ p∈S, ∀ q∈S, q-p<D) → (S.card:ℝ)≤U) (j : ℕ) :
    ((near A r (2^j*D)).card:ℝ) ≤ (j+1)*U := by
  have sub (t : ℕ) : near A r t ⊆ A := filter_subset _ _
  induction j with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_add]
    apply cap _ (sub _)
    intro p hp q hq
    have hl := (mem_filter.mp hp).2
    have hq' := top q (sub _ hq)
    omega
  | succ j ih =>
    let t := 2^j*D
    let inner := near A r t
    let outer := near A r (2*t) \ inner
    have hcap : (outer.card:ℝ) ≤ U := by
      apply cap _ (sdiff_subset.trans (sub _))
      intro p hp q hq
      obtain ⟨hpa,hpi⟩ := mem_sdiff.mp hp
      obtain ⟨hqa,hqi⟩ := mem_sdiff.mp hq
      obtain ⟨pA,pr⟩ := mem_filter.mp hpa
      obtain ⟨qA,qr⟩ := mem_filter.mp hqa
      have pbelow := top p pA
      have qbelow := top q qA
      have gap : t≤r-q := by
        by_contra! hh
        exact hqi (mem_filter.mpr ⟨qA,hh⟩)
      by_contra! dist
      exact none ⟨p,pA,q,qA,r,hr,by omega,by omega,dist,by omega⟩
    have inc : inner ⊆ near A r (2*t) := by
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨a,by omega⟩
    have eq : outer.card + inner.card = (near A r (2*t)).card :=
      card_sdiff_add_card_eq_card inc
    have eq' : (outer.card:ℝ) + inner.card = (near A r (2*t)).card := by exact_mod_cast eq
    have ih' : (inner.card:ℝ) ≤ (j+1)*U := ih
    rw [pow_succ,show 2^j*2*D=2*t by dsimp [t]; ring,Nat.cast_succ]
    linarith

theorem pattern_of_density {A : Finset ℕ} (ne : A.Nonempty) {D j : ℕ} (hd : 0<D)
    (diam : ∀ p∈A, ∀ q∈A, q-p<2^j*D) {U : ℝ}
    (cap : ∀ S ⊆ A, (∀ p∈S, ∀ q∈S, q-p<D) → (S.card:ℝ)≤U)
    (dense : (j+1)*U < (A.card:ℝ)) : Pattern A D := by
  by_contra no
  let r := A.max' ne
  have hr : r∈A := A.max'_mem ne
  have e : near A r (2^j*D)=A := filter_true_of_mem (fun p hp => diam p hp r hr)
  have h := annuli hr (fun p hp => A.le_max' p hp) hd no cap j
  rw [e] at h
  linarith

theorem dense_piece {A : Finset ℕ} {L len w : ℕ} (hw : 0<w)
    (inside : ∀ p∈A, L≤p ∧ p≤L+len) (T : ℝ)
    (dense : ((len/w+1:ℕ):ℝ)*T < A.card) :
    ∃ S ⊆ A, T<(S.card:ℝ) ∧ ∀ p∈S, ∀ q∈S, q-p<w := by
  let idx := fun p : ℕ => (p-L)/w
  let I := range (len/w+1)
  let fiber := fun i : ℕ => A.filter (fun p => idx p=i)
  have eq : A.card = ∑ i∈I, (fiber i).card := by
    apply card_eq_sum_card_fiberwise
    intro p hp
    apply mem_range.mpr
    have h := Nat.div_le_div_right (c:=w) (show p-L≤len by have := inside p hp; omega)
    exact Nat.lt_succ_of_le h
  by_contra! no
  have cap (i : ℕ) (hi : i∈I) : ((fiber i).card:ℝ)≤T := by
    by_contra! big
    obtain ⟨p,hp,q,hq,hfar⟩ := no (fiber i) (filter_subset _ _) big
    obtain ⟨pA,pi⟩ := mem_filter.mp hp
    obtain ⟨qA,qi⟩ := mem_filter.mp hq
    have pL := (inside p pA).1
    have qL := (inside q qA).1
    change (p-L)/w=i at pi
    change (q-L)/w=i at qi
    have ep := Nat.div_add_mod (p-L) w
    have eq' := Nat.div_add_mod (q-L) w
    rw [pi] at ep
    rw [qi] at eq'
    have := Nat.mod_lt (q-L) hw
    omega
  have sum := sum_le_sum cap
  have e : (A.card:ℝ)=∑ i∈I, ((fiber i).card:ℝ) := by exact_mod_cast eq
  rw [←e] at sum
  simpa [I] using (lt_irrefl _ (dense.trans_le' (by simpa [I] using sum)))

/-- Any set of primes contained in a short cell obeys the checked interval sieve. -/
lemma short_capacity {S : Finset ℕ} {D n : ℕ} (hd : 0<D) {z : ℝ} (hz : 1<z)
    (hzn : z≤n) (primes : ∀ p∈S, n<p ∧ p.Prime) (short : ∀ p∈S, ∀ q∈S, q-p<D) :
    (S.card:ℝ) ≤ D/log z+z^2 := by
  have logp := log_pos hz
  by_cases ne : S.Nonempty
  · let p := S.min' ne
    let a := p-1
    have hp : p∈S := S.min'_mem ne
    have hu := primes p hp
    have base : n≤a := by dsimp [a]; omega
    have sub : S ⊆ (Ioc a (a+D)).filter Nat.Prime := by
      intro q hq
      have above := S.min'_le q hq
      have dd := short p hp q hq
      change p≤q at above
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [a]; omega,by dsimp [a]; omega⟩,(primes q hq).2⟩
    have e := Erdos473Selberg.interval_prime_upper (x:=(a:ℝ)) (y:=((a+D:ℕ):ℝ))
      (q:=1) 0 (by positivity) (by exact_mod_cast Nat.le_add_right a D)
      (hzn.trans (by exact_mod_cast base)) (by decide) hz
    have hsub : (S.card:ℝ) ≤ (((Ioc a (a+D)).filter Nat.Prime).card:ℝ) := by exact_mod_cast card_le_card sub
    apply hsub.trans
    simp only [Nat.floor_natCast] at e
    simpa [Nat.ModEq,Nat.mod_one] using e
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp only [card_empty,Nat.cast_zero]
    positivity

end Erdos473TripleSupply

end

section

/- A small cluster of suitable primes inside the upper part of an ordinary
dyadic interval. Only the total number of primes enters the lower bound. -/

namespace Erdos473MatchingBand

open Real Finset Erdos473TripleConstants Erdos473TripleSupply

abbrev base := 90953418231753380142

def CountInput : Prop := ∀ N : ℕ, base≤N →
  0.0127*(N:ℝ)/log N < (((Ioc (33*N/34) N).filter Nat.Prime).card:ℝ)

def left (n : ℕ) := 33*(2*n)/34
noncomputable def reserve (H : ℝ) := 8*⌈C*H^3⌉₊+8
noncomputable def band (n : ℕ) (H : ℝ) :=
  (Ioc (left n) (2*n-reserve H)).filter Nat.Prime

lemma retained (count : CountInput) {n : ℕ} (hn : base≤n) {H : ℝ} (hH : H=log (2*(n:ℝ))) :
    0.02538*(n:ℝ)/H < ((band n H).card:ℝ) := by
  have nr : (90953418231753380142:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨hh,hpow⟩ := power_budget nr hH
  have hp : 0<H := by linarith
  let A := (Ioc (left n) (2*n)).filter Nat.Prime
  have full : 0.0254*(n:ℝ)/H < (A.card:ℝ) := by
    have z := count (2*n) (by omega)
    push_cast at z
    simpa only [A,left,hH,show (0.0254:ℝ)*n=0.0127*(2*n) by ring] using z
  let B := band n H
  have sub : A ⊆ B ∪ Ioc (2*n-reserve H) (2*n) := by
    intro p hp
    obtain ⟨⟨low,hi⟩,pr⟩ := (show (left n<p ∧ p≤2*n) ∧ p.Prime by simpa [A] using hp)
    by_cases u : p≤2*n-reserve H
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,u⟩,pr⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hi⟩)
  have t := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at t
  have lost : (A.card:ℝ) ≤ B.card + (reserve H:ℝ) := by
    exact_mod_cast (show A.card ≤ B.card + reserve H by omega)
  have cap : (reserve H:ℝ) ≤ 9*C*H^3 := by
    have ceil := Nat.ceil_lt_add_one (show 0≤C*H^3 by dsimp [C]; positivity)
    simp only [reserve,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hcube : 1≤H^3 := one_le_pow₀ (by linarith : 1 ≤ H)
    dsimp [C] at *
    linarith
  apply (div_lt_iff₀ hp).mpr
  have raw := (div_lt_iff₀ hp).mp full
  have e₁ := mul_le_mul_of_nonneg_right lost hp.le
  have e₂ := mul_le_mul_of_nonneg_right cap hp.le
  change 0.02538*(n:ℝ)<(B.card:ℝ)*H
  dsimp [C] at *
  nlinarith only [raw,e₁,e₂,hpow,nr]

lemma prime_bucket (count : CountInput) {n : ℕ} (hn : base≤n) {H : ℝ} (hH : H=log (2*(n:ℝ))) :
    ∃ S ⊆ band n H, 0.56*C*H^2<(S.card:ℝ) ∧ ∀ p∈S, ∀ q∈S, q-p<width H := by
  have nr : (90953418231753380142:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨hh,hpow⟩ := power_budget nr hH
  have hp : 0<H := by linarith
  have hc1 : 1≤H^3 := one_le_pow₀ (by linarith : 1 ≤ H)
  have hc4 : H^3≤H^4 := by nlinarith only [mul_nonneg (show 0≤H^3 by positivity) (show 0≤H-1 by linarith)]
  have wlo : 1.309*C*H^3 ≤ (width H:ℝ) := by
    have h := Nat.lt_floor_add_one (1.31*C*H^3)
    change _ ≤ (⌊1.31*C*H^3⌋₊:ℝ)
    dsimp [C] at *; linarith
  have wp : 0<width H := by exact_mod_cast (show 0<(width H:ℝ) by dsimp [C] at wlo; linarith)
  let len := 2*n-left n
  have hl : 17*len ≤ n+17 := by dsimp [len,left]; omega
  have hl' : 17*(len:ℝ)≤n+17 := by exact_mod_cast hl
  have inside (p : ℕ) (h : p∈band n H) : left n≤p ∧ p≤left n+len := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp h).1
    dsimp [len]; omega
  apply dense_piece wp inside
  let bins := len/width H+1
  have nb : bins*width H≤len+width H := by
    dsimp [bins]; rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have nb' : (bins:ℝ)*width H≤len+width H := by exact_mod_cast nb
  have wb := Nat.floor_le (show 0≤1.31*C*H^3 by dsimp [C]; positivity)
  change (width H:ℝ)≤_ at wb
  have wd : 0.56*C*H^2*H ≤ 0.428*(width H:ℝ) := by
    dsimp [C] at *; nlinarith only [wlo,hc1]
  have prod := mul_le_mul_of_nonneg_left wd (Nat.cast_nonneg (α:=ℝ) bins)
  have bound : (bins:ℝ)*(0.56*C*H^2)*H < 0.02538*(n:ℝ) := by
    dsimp [C] at *
    nlinarith only [prod,nb',hl',wb,hpow,hc4,nr]
  exact ((lt_div_iff₀ hp).mpr bound).trans (retained count hn hH)

/-- A small gap for expansion and a three-prime repair with a large first
gap both lie in the same buffered interval. -/
theorem supply (count : CountInput) {n : ℕ} (hn : base≤n) {H : ℝ} (hH : H=log (2*(n:ℝ))) :
    (∃ p∈band n H, ∃ q∈band n H, p<q ∧ (q:ℝ)-p≤10*H) ∧
    ∃ p∈band n H, ∃ q∈band n H, ∃ r∈band n H, p<q ∧ q<r ∧
      0.368*C*H^2≤(q:ℝ)-p ∧ q-p≤r-q ∧ r-p<width H := by
  have nr : (90953418231753380142:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hh,hpow⟩ := power_budget nr hH
  obtain ⟨S,sub,many,diam⟩ := prime_bucket count hn hH
  have pos : 0<H := by linarith
  have sqp : 0<H^2 := by positivity
  have ne : S.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0<(S.card:ℝ) by dsimp [C] at many; linarith))
  have wle : (width H:ℝ) ≤ 1.31*C*H^3 := Nat.floor_le (by dsimp [C]; positivity)
  constructor
  · let L := S.min' ne
    let w := ⌈9*H⌉₊
    have lo : 9*H≤(w:ℝ) := Nat.le_ceil _
    have hi : (w:ℝ)<9*H+1 := Nat.ceil_lt_add_one (by linarith)
    have wp : 0<w := by exact_mod_cast (show 0<(w:ℝ) by linarith)
    have inside (p : ℕ) (hp : p∈S) : L≤p ∧ p≤L+width H := by
      have dl := diam L (S.min'_mem ne) p hp
      exact ⟨S.min'_le p hp,by omega⟩
    have hsmall : (((width H)/w+1:ℕ):ℝ) * 1 < (S.card:ℝ) := by
      let b := (width H)/w
      have eq : (b:ℝ)*w ≤ width H := by exact_mod_cast Nat.div_mul_le_self (width H) w
      have v := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) b)
      change ((b+1:ℕ):ℝ)*1 < _
      push_cast
      have big : 1≤H^2 := one_le_pow₀ (by linarith : 1 ≤ H)
      have z := mul_lt_mul_of_pos_right many pos
      dsimp [C] at *
      by_contra! small
      have bad := mul_le_mul_of_nonneg_right small pos.le
      nlinarith only [eq,v,wle,z,bad,hh,big,mul_nonneg (sub_nonneg.mpr big) pos.le]
    obtain ⟨V,vS,cnt,dia⟩ := dense_piece wp inside 1 hsmall
    obtain ⟨p,hp,q,hq,neq⟩ := one_lt_card.mp (by exact_mod_cast (show (1:ℝ)<V.card from cnt))
    have order {p q : ℕ} (hp : p∈V) (hq : q∈V) (lt : p<q) :
        (q:ℝ)-p≤10*H := by
      have e : ((q-p:ℕ):ℝ)<w := by exact_mod_cast dia p hp q hq
      rw [Nat.cast_sub lt.le] at e
      linarith
    rcases lt_or_gt_of_ne neq with lt|lt
    · exact ⟨p,sub (vS hp),q,sub (vS hq),lt,order hp hq lt⟩
    · exact ⟨q,sub (vS hq),p,sub (vS hp),lt,order hq hp lt⟩
  · obtain ⟨j,z,zp,zu,sz,cost⟩ := scales hh
    have dlo : 0.368*C*H^2≤(gap H:ℝ) := Nat.le_ceil _
    have dp : 0<gap H := by exact_mod_cast (show 0<(gap H:ℝ) by dsimp [C] at dlo; linarith)
    have zle : z≤n := by
      have he : H≤H^4 := by nlinarith only [mul_nonneg (show 0≤H^3-1 from sub_nonneg.mpr
        (one_le_pow₀ (by linarith : 1≤H))) pos.le]
      linarith
    have cap (V : Finset ℕ) (vS : V⊆S) (span : ∀ p∈V, ∀ q∈V, q-p<gap H) :
        (V.card:ℝ) ≤ (gap H:ℝ)/log z+z^2 := by
      apply short_capacity dp zp zle _ span
      intro p hp
      have e := mem_filter.mp (sub (vS hp))
      have l := (mem_Ioc.mp e.1).1
      dsimp [left] at l
      exact ⟨by omega,e.2⟩
    obtain ⟨p,hp,q,hq,r,hr,pq,qr,large,sl⟩ := pattern_of_density ne dp
      (fun p hp q hq => (diam p hp q hq).trans sz) cap
      (by dsimp [C] at many cost ⊢; linarith)
    have ge : (gap H:ℝ)≤((q-p:ℕ):ℝ) := by exact_mod_cast large
    rw [Nat.cast_sub pq.le] at ge
    exact ⟨p,sub hp,q,sub hq,r,sub hr,pq,qr,dlo.trans ge,sl,diam p hp r hr⟩

end Erdos473MatchingBand

end

section

/- Control of the cubic boundary size under a reflection-shell step. -/

namespace Erdos473MatchingScale

open Real Erdos473TripleConstants

lemma child_budget {n m : ℕ} {H : ℝ} (hn : 90953418231753380142 ≤ n)
    (hH : H = log (2*(n:ℝ))) (low : 16*n ≤ 17*m+17) :
    C*(H^3-0.183*H^2) ≤ C*(log (2*(m:ℝ)))^3 := by
  have nr : (90953418231753380142:ℝ) ≤ n := by exact_mod_cast hn
  have mr : 16*(n:ℝ) ≤ 17*m+17 := by exact_mod_cast low
  have hh := (power_budget nr hH).1
  have mp : 0 < (m:ℝ) := by linarith
  have hl := log_le_log (show 0 < 2*(n:ℝ) by linarith)
    (show 2*(n:ℝ) ≤ 1.0628*(2*(m:ℝ)) by linarith)
  rw [←hH,log_mul (by norm_num : (1.0628:ℝ) ≠ 0) (by positivity)] at hl
  have c : log (1.0628:ℝ) ≤ (0:ℕ)+0.061 :=
    Erdos473LogBounds.log_constant 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at c
  have h := pow_le_pow_left₀ (show 0 ≤ H-0.061 by linarith)
    (show H-0.061 ≤ log (2*(m:ℝ)) by linarith) 3
  apply mul_le_mul_of_nonneg_left _ (by norm_num [C])
  nlinarith only [h,hh]

lemma grow_budget {k d : ℕ} {H : ℝ} (hh : 45 ≤ H)
    (hk : (k:ℝ) ≤ 0.99*C*H^3) (hd : (d:ℝ) ≤ 5*H) :
    ((k+d:ℕ):ℝ) ≤ C*(H^3-0.183*H^2) := by
  push_cast
  have h2 := mul_nonneg (sq_nonneg H) (show 0 ≤ H-40 by linarith)
  have h1 := mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H-1 by linarith)
  dsimp [C] at *
  nlinarith only [hk,hd,h2,h1,hh]

lemma shrink_budget {k d : ℕ} {H : ℝ} (dk : d≤k) (hk : (k:ℝ) ≤ C*H^3)
    (hd : 0.368*C*H^2 ≤ 2*(d:ℝ)) :
    ((k-d:ℕ):ℝ) ≤ C*(H^3-0.183*H^2) := by
  rw [Nat.cast_sub dk]
  dsimp [C] at *
  nlinarith [sq_nonneg H]

lemma child_ratio {n m j : ℕ} {H : ℝ} (hh : 45≤H) (hn : 1000000000000*H^4 ≤ n)
    (low : 16*n ≤ 17*m+17) (hj : (j:ℝ) ≤ 2*C*H^3) :
    10000*j ≤ m := by
  have mr : 16*(n:ℝ) ≤ 17*m+17 := by exact_mod_cast low
  have h4 := mul_nonneg (show 0 ≤ H^3 by positivity) (show 0 ≤ H-1 by linarith)
  have h3 : 1≤H^3 := one_le_pow₀ (by linarith : 1 ≤ H)
  dsimp [C] at *
  exact_mod_cast (show 10000*(j:ℝ) ≤ m by nlinarith only [mr,hj,hn,h4,h3])

end Erdos473MatchingScale

end

section

/- The buffered prime cluster supplies the two operations of the boundary induction. -/

namespace Erdos473LargeMatching

open Real Erdos473TripleConstants Erdos473MatchingBand Erdos473MatchingScale
open Erdos473MatchingInduction

lemma odd_label {p n : ℕ} {H : ℝ} (hn : base ≤ n) (hp : p ∈ band n H) :
    p.Prime ∧ p%2 = 1 := by
  obtain ⟨hit,pr⟩ := Finset.mem_filter.mp hp
  have low := (Finset.mem_Ioc.mp hit).1
  dsimp [base] at hn
  dsimp [left] at low
  obtain ⟨a,ha⟩ := pr.odd_of_ne_two (by omega)
  exact ⟨pr,by omega⟩

lemma coordinates {p n : ℕ} {H : ℝ} (hn : base ≤ n) (hp : p ∈ band n H) :
    ∃ u t : ℕ, n=u+2*t ∧ p=n+u+1 ∧ 16*n ≤ 17*u+17 ∧
      u+8*⌈C*H^3⌉₊+8 ≤ n := by
  obtain ⟨hit,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hit
  have odd := (odd_label hn hp).2
  dsimp [base] at hn
  dsimp [left] at lo
  dsimp [reserve] at hi
  refine ⟨p-n-1,(2*n+1-p)/2,?_,?_,?_,?_⟩ <;> omega

theorem big_step (count : CountInput) (n k : ℕ) (hn : base < n) (_ : 2 ≤ n)
    (bound : SizeBound C n k) (_ : 10000*k ≤ n) : BigStep C n k := by
  let H := log (2*(n:ℝ))
  have eqH : H=log (2*(n:ℝ)) := rfl
  have nr : (90953418231753380142:ℝ) ≤ n := by exact_mod_cast hn.le
  obtain ⟨hh,power⟩ := power_budget nr eqH
  have hk : (k:ℝ) ≤ C*H^3 := bound
  have cap : k ≤ ⌈C*H^3⌉₊ := by exact_mod_cast hk.trans (Nat.le_ceil _)
  have cube : 0 ≤ H^3 := by positivity
  have cp : 0 ≤ C*H^3 := by positivity
  have nbase : 90953418231753380142 ≤ n := hn.le
  obtain ⟨pair,triple⟩ := supply count hn.le eqH
  by_cases slack : (k:ℝ) ≤ 0.99*C*H^3
  · obtain ⟨p,hp,q,hq,pq,small⟩ := pair
    obtain ⟨u,t,nsize,pval,low,buf⟩ := coordinates hn.le hp
    obtain ⟨pp,op⟩ := odd_label hn.le hp
    obtain ⟨qp,oq⟩ := odd_label hn.le hq
    let d := (q-p)/2
    have qval : q=p+2*d := by dsimp [d]; omega
    have hd : 0<d := by omega
    have qr : (q:ℝ)=p+2*(d:ℝ) := by exact_mod_cast qval
    have ds : (d:ℝ) ≤ 5*H := by linarith
    have dc : (d:ℝ) ≤ C*H^3 := by
      have hv := mul_nonneg (show 0 ≤ H^2-1 from sub_nonneg.mpr
        (one_le_pow₀ (by linarith : 1≤H))) (show 0 ≤ H by linarith)
      dsimp [C] at *; nlinarith only [ds,hv,hh]
    have capd : d ≤ ⌈C*H^3⌉₊ := by exact_mod_cast dc.trans (Nat.le_ceil _)
    let m := u+2*k+2*d
    have lm : 16*n ≤ 17*m+17 := by dsimp [m]; omega
    have nextB := child_budget nbase eqH lm
    have bud := grow_budget hh slack ds
    have sz : ((k+d:ℕ):ℝ) ≤ 2*C*H^3 := by push_cast; linarith
    refine BigStep.grow u t d nsize hd (by omega) (by simpa [←pval] using pp)
      (by simpa [←pval,←qval] using qp) ?_
    exact ⟨by dsimp [m] at *; omega,by dsimp [m] at *; omega,
      bud.trans nextB,child_ratio hh power lm sz⟩
  · obtain ⟨p,hp,q,hq,r,hr,pq,qr,gap,order,w⟩ := triple
    obtain ⟨u,t,nsize,pval,low,buf⟩ := coordinates hn.le hp
    obtain ⟨pp,op⟩ := odd_label hn.le hp
    obtain ⟨qp,oq⟩ := odd_label hn.le hq
    obtain ⟨rp,orp⟩ := odd_label hn.le hr
    let d := (q-p)/2
    let e := (r-q)/2
    have qval : q=p+2*d := by dsimp [d]; omega
    have rval : r=q+2*e := by dsimp [e]; omega
    have hd : 0<d := by omega
    have de : d≤e := by omega
    have qr' : (q:ℝ) = p+2*(d:ℝ) := by exact_mod_cast qval
    have width_le : (width H:ℝ) ≤ 1.31*C*H^3 := Nat.floor_le (by positivity)
    have dist : 2*d+2*e < width H := by omega
    have dr : 2*(d:ℝ)+2*(e:ℝ) < width H := by exact_mod_cast dist
    have de' : (d:ℝ) ≤ e := by exact_mod_cast de
    have space : 2*d+e≤k := by
      have h : 2*(d:ℝ)+e ≤ k := by dsimp [C] at *; nlinarith only [slack,width_le,dr,de',cube]
      exact_mod_cast h
    let m := u+2*k
    have lm : 16*n ≤ 17*m+17 := by dsimp [m]; omega
    have bud := shrink_budget (show d≤k by omega) hk (by linarith : 0.368*C*H^2 ≤ 2*(d:ℝ))
    have sz : ((k-d:ℕ):ℝ) ≤ 2*C*H^3 := by
      rw [Nat.cast_sub (by omega : d≤k)]
      linarith [Nat.cast_nonneg (α:=ℝ) d]
    refine BigStep.shrink u t d e nsize hd (by omega) space de
      (by simpa [←pval] using pp) (by simpa [←pval,←qval] using qp)
      (by simpa [←pval,←qval,←rval] using rp) ?_
    exact ⟨by dsimp [m] at *; omega,by dsimp [m] at *; omega,
      bud.trans (child_budget nbase eqH lm),child_ratio hh power lm sz⟩

end Erdos473LargeMatching

end
