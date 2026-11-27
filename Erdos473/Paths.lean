module

public import Erdos473.Imports

/-!
# Prime-sum paths and boundary matchings

Reflections in prime sums partition an interval into paths. The boundary records
the endpoints and their pairing so that interval expansion and contraction preserve
the existence of a spanning path. Explicit schedules realize the smallest boundaries.
-/

@[expose] public section

section

namespace Erdos473Shell

/-- The strand starting at index r, with k further steps after its first pair. -/
def strand (L t d r : ℕ) : ℕ → List ℕ
  | 0 => [L + 2 * r + 1, L + 2 * (t - r)]
  | k + 1 => [L + 2 * r + 1, L + 2 * (t - r)] ++ strand L t d (r + d) k

theorem strand_mem (L t d r k x : ℕ) :
    x ∈ strand L t d r k ↔ ∃ j ≤ k,
      x = L + 2 * (r + j * d) + 1 ∨ x = L + 2 * (t - (r + j * d)) := by
  induction k generalizing r with
  | zero => simp [strand]
  | succ k ih =>
    simp only [strand, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact ⟨0, by omega, by simpa using hx⟩
      · refine ⟨j + 1, by omega, ?_⟩
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx
    · rintro ⟨j, hj, hx⟩
      cases j with
      | zero => exact Or.inl (by simpa using hx)
      | succ j =>
        exact Or.inr ⟨j, by omega, by
          simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx⟩

theorem strand_head (L t d r k : ℕ) :
    (strand L t d r k).head? = some (L + 2 * r + 1) := by
  cases k <;> simp [strand]

theorem strand_last (L t d r k : ℕ) :
    (strand L t d r k).getLast? = some (L + 2 * (t - (r + k * d))) := by
  induction k generalizing r with
  | zero => simp [strand]
  | succ k ih =>
    rw [strand, List.getLast?_append, ih]
    simp only [Option.some_or, Option.some.injEq, Nat.succ_mul]
    omega

theorem strand_nodup (L t d r k : ℕ) (hd : 0 < d) (ht : r + k * d < t) :
    (strand L t d r k).Nodup := by
  induction k generalizing r with
  | zero =>
    simp only [strand, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_self, and_true]
    omega
  | succ k ih =>
    rw [Nat.succ_mul] at ht
    rw [strand, List.nodup_append]
    refine ⟨by simp; omega, ih (r+d) (by omega), ?_⟩
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨j, hj, hy⟩ := (strand_mem ..).mp hy
    have hjd : j * d ≤ k * d := Nat.mul_le_mul_right _ hj
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

theorem strand_chain (L t d r k : ℕ) (ht : r + k * d < t)
    (hp : (2 * L + 2 * t + 1).Prime)
    (hq : (2 * L + 2 * t + 1 + 2 * d).Prime) :
    (strand L t d r k).IsChain (fun a b => (a + b).Prime) := by
  induction k generalizing r with
  | zero =>
    rw [strand, List.isChain_pair]
    convert hp using 1
    simp at ht
    omega
  | succ k ih =>
    rw [Nat.succ_mul] at ht
    rw [strand, List.isChain_append, List.isChain_pair]
    refine ⟨?_, ih (r+d) (by omega), ?_⟩
    · convert hp using 1
      omega
    · intro a ha b hb
      rw [strand_head] at hb
      change some (L + 2 * (t - r)) = some a at ha
      simp only [Option.mem_def, Option.some.injEq] at ha hb
      convert hq using 1
      omega

/-- The complete shell splits into one strand for each residue modulo d. -/
def shellStrand (L t d r : ℕ) : List ℕ :=
  strand L t d r ((t - 1 - r) / d)

theorem shell_index {t d r i : ℕ} (hd : 0 < d) (hr : r < d) (hi : i < t) :
    (∃ j ≤ (t - 1 - r) / d, i = r + j * d) ↔ i % d = r := by
  constructor
  · rintro ⟨j, _, rfl⟩
    simp [Nat.mod_eq_of_lt hr]
  · intro h
    have hdiv := Nat.mod_add_div i d
    rw [h, Nat.mul_comm] at hdiv
    exact ⟨i / d, (Nat.le_div_iff_mul_le hd).mpr (by omega), hdiv.symm⟩

theorem shell_bound {t d r : ℕ} (hr : r < t) :
    r + (t-1-r) / d * d < t := by
  have h := Nat.div_mul_le_self (t-1-r) d
  omega

theorem shell_odd_mem {L t d r i : ℕ} (hd : 0 < d) (hr : r < d) (hi : i < t) :
    L + 2 * i + 1 ∈ shellStrand L t d r ↔ i % d = r := by
  rw [shellStrand, strand_mem, ← shell_index hd hr hi]
  constructor
  · rintro ⟨j, hj, h | h⟩ <;> exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, Or.inl rfl⟩

theorem shell_even_mem {L t d r i : ℕ} (hd : 0 < d) (hdt : d ≤ t) (hr : r < d)
    (hi : i < t) :
    L + 2 * (t - i) ∈ shellStrand L t d r ↔ i % d = r := by
  rw [shellStrand, strand_mem, ← shell_index hd hr hi]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · omega
    · have hbound := shell_bound (d := d) (r := r) (t := t) (by omega)
      have hjd := Nat.mul_le_mul_right d hj
      exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, Or.inr rfl⟩

theorem shell_endpoints {L t d r : ℕ} (hr : r < t) :
    (shellStrand L t d r).head? = some (L + 2 * r + 1) ∧
      (shellStrand L t d r).getLast? = some (L + 2 + 2 * ((t - 1 - r) % d)) := by
  refine ⟨strand_head .., ?_⟩
  rw [shellStrand, strand_last]
  have h := Nat.mod_add_div (t-1-r) d
  rw [Nat.mul_comm] at h
  congr 1
  omega

theorem shell_properties {L t d : ℕ} (hd : 0 < d) (hdt : d ≤ t)
    (hp : (2 * L + 2 * t + 1).Prime) (hq : (2 * L + 2 * t + 1 + 2 * d).Prime)
    (r : Fin d) :
    (shellStrand L t d r).Nodup ∧
      (shellStrand L t d r).IsChain (fun a b => (a+b).Prime) := by
  have hr : r.val < t := lt_of_lt_of_le r.isLt hdt
  exact ⟨strand_nodup _ _ _ _ _ hd (shell_bound hr), strand_chain _ _ _ _ _ (shell_bound hr) hp hq⟩

theorem shell_mem_bounds {L t d r x : ℕ} (hr : r < t) (hx : x ∈ shellStrand L t d r) :
    L < x ∧ x ≤ L + 2 * t := by
  obtain ⟨j, hj, hx⟩ := (strand_mem ..).mp hx
  have hbound := shell_bound (d := d) hr
  have hjd := Nat.mul_le_mul_right d hj
  rcases hx with hx | hx <;> omega

theorem shell_unique {L t d x : ℕ} (hd : 0 < d) (hdt : d ≤ t) (hx : L < x ∧ x ≤ L + 2*t) :
    ∃! r : Fin d, x ∈ shellStrand L t d r := by
  by_cases ho : (x-L) % 2 = 1
  · let i := (x-L-1)/2
    have hi : i < t := by dsimp [i]; omega
    have hx' : x = L + 2 * i + 1 := by dsimp [i]; omega
    rw [hx']
    refine ⟨⟨i%d, Nat.mod_lt _ hd⟩, (shell_odd_mem hd (Nat.mod_lt _ hd) hi).mpr rfl, ?_⟩
    intro s hs
    exact Fin.ext ((shell_odd_mem hd s.isLt hi).mp hs).symm
  · let i := t - (x-L)/2
    have hi : i < t := by dsimp [i]; omega
    have hx' : x = L + 2 * (t - i) := by dsimp [i]; omega
    rw [hx']
    refine ⟨⟨i%d, Nat.mod_lt _ hd⟩, (shell_even_mem hd hdt (Nat.mod_lt _ hd) hi).mpr rfl, ?_⟩
    intro s hs
    exact Fin.ext ((shell_even_mem hd hdt s.isLt hi).mp hs).symm

/-- Two prime sums at distance 2d partition the whole interval into d disjoint paths.
The displayed endpoints all belong to the first 2d positions of the interval. -/
theorem shell_decomposition (L t d : ℕ) (hd : 0 < d) (hdt : d ≤ t)
    (hp : (2 * L + 2 * t + 1).Prime) (hq : (2 * L + 2 * t + 1 + 2 * d).Prime) :
    ∃ paths : Fin d → List ℕ,
      (∀ r : Fin d,
        (paths r).Nodup ∧ (paths r).IsChain (fun a b => (a+b).Prime) ∧
        (paths r).head? = some (L + 2*r + 1) ∧
        (paths r).getLast? = some (L + 2 + 2 * ((t - 1 - r) % d)) ∧
        ∀ x ∈ paths r, L < x ∧ x ≤ L + 2*t) ∧
      ∀ x, L < x ∧ x ≤ L + 2*t → ∃! r, x ∈ paths r := by
  refine ⟨fun r => shellStrand L t d r, ?_, fun _ => shell_unique hd hdt⟩
  intro r
  have hr := lt_of_lt_of_le r.isLt hdt
  obtain ⟨hnd, hchain⟩ := shell_properties hd hdt hp hq r
  obtain ⟨hfirst, hlast⟩ := shell_endpoints (L := L) (d := d) hr
  exact ⟨hnd, hchain, hfirst, hlast, fun _ => shell_mem_bounds hr⟩

end Erdos473Shell

namespace Erdos473CoinPaths
abbrev PathAt (n : ℕ) := ∃ e : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val+1 < n,
  ((e k).val + 1 + ((e ⟨k.val+1,h⟩).val + 1)).Prime

abbrev ListPath (n : ℕ) := ∃ l : List ℕ, l.Nodup ∧
  (∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n) ∧ l.IsChain (fun x y => (x+y).Prime)

end Erdos473CoinPaths

namespace Erdos473Twin
theorem perm_of_list (n : ℕ) (l : List ℕ) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n)
    (hch : l.IsChain (fun a b => (a + b).Prime)) :
    ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime := by
  have hlen : l.length = n := by
    have h1 : l.toFinset = Finset.Icc 1 n := by
      ext x
      simp [hmem]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Nat.card_Icc] at h2
    omega
  subst hlen
  have hpos : ∀ i (hi : i < l.length), 1 ≤ l[i] ∧ l[i] ≤ l.length :=
    fun i hi => (hmem _).mp (List.getElem_mem hi)
  have hinj : Function.Injective
      (fun k : Fin l.length => (⟨l[k.val] - 1, by have := hpos k.val k.isLt; omega⟩ :
        Fin l.length)) := by
    intro i j hij
    have h := congrArg Fin.val hij
    simp only at h
    have hi := hpos i.val i.isLt
    have hj := hpos j.val j.isLt
    have hij' : l[i.val] = l[j.val] := by omega
    exact Fin.ext (hnd.getElem_inj_iff.mp hij')
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro k h
  have hc := (List.isChain_iff_getElem.mp hch) k.val h
  have hk := hpos k.val k.isLt
  have hk1 := hpos (k.val + 1) h
  show (l[k.val] - 1 + 1 + (l[k.val + 1] - 1 + 1)).Prime
  rw [Nat.sub_add_cancel hk.1, Nat.sub_add_cancel hk1.1]
  exact hc

end Erdos473Twin

end

section

/- Contract disjoint prescribed top links against a disjoint matching of central shell strands. -/

namespace Erdos473MatchingTransfer

variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype C]

/-- Left and right preimages of the two ends of each central strand. -/
structure Interface (A B C : Type) where
  top : A ≃ B
  left : C ↪ A
  right : C ↪ B
  apart : ∀ i j, top (left i) ≠ right j

abbrev Open {X : Type} (f : C ↪ X) := {x : X // ∀ i, x≠f i}

namespace Interface

variable (s : Interface A B C)

open Classical in
noncomputable def closeRight (b : B) : Option C :=
  if h : ∃ c, b=s.right c then some h.choose else none

lemma closeRight_some {b : B} {c : C} : s.closeRight b = some c ↔ b=s.right c := by
  classical
  unfold closeRight
  split_ifs with h
  · constructor
    · intro e; cases Option.some.inj e; exact h.choose_spec
    · intro e; rw [←s.right.injective (h.choose_spec.symm.trans e)]
  · simp [show ¬ _ by exact fun e => h ⟨c,e⟩]

lemma closeRight_none {b : B} : s.closeRight b = none ↔ ∀ c, b≠s.right c := by
  classical
  simp [closeRight]

open Classical in
noncomputable def closeLeft (a : A) : Option C :=
  if h : ∃ c, a=s.left c then some h.choose else none

lemma closeLeft_some {a : A} {c : C} : s.closeLeft a=some c ↔ a=s.left c := by
  classical
  unfold closeLeft
  split_ifs with h
  · constructor
    · intro e; cases Option.some.inj e; exact h.choose_spec
    · intro e; rw [←s.left.injective (h.choose_spec.symm.trans e)]
  · simp [show ¬ _ by exact fun e => h ⟨c,e⟩]

lemma closeLeft_none {a : A} : s.closeLeft a=none ↔ ∀ c, a≠s.left c := by
  classical
  simp [closeLeft]

noncomputable def next (i : Open s.left) : Open s.right :=
  match h : s.closeRight (s.top i.val) with
  | none => ⟨s.top i.val,s.closeRight_none.mp h⟩
  | some c => ⟨s.top (s.left c),s.apart c⟩

noncomputable def prev (j : Open s.right) : Open s.left :=
  match h : s.closeLeft (s.top.symm j.val) with
  | none => ⟨s.top.symm j.val,s.closeLeft_none.mp h⟩
  | some c => ⟨s.top.symm (s.right c),fun t he => s.apart t c (by rw [←he]; simp)⟩

lemma next_none (i : Open s.left) (h : s.closeRight (s.top i.val)=none) :
    (s.next i).val=s.top i.val := by unfold next; split <;> simp_all

lemma next_some (i : Open s.left) (c : C) (h : s.closeRight (s.top i.val)=some c) :
    (s.next i).val=s.top (s.left c) := by unfold next; split <;> simp_all

lemma prev_none (j : Open s.right) (h : s.closeLeft (s.top.symm j.val)=none) :
    (s.prev j).val=s.top.symm j.val := by unfold prev; split <;> simp_all

lemma prev_some (j : Open s.right) (c : C) (h : s.closeLeft (s.top.symm j.val)=some c) :
    (s.prev j).val=s.top.symm (s.right c) := by unfold prev; split <;> simp_all

theorem next_prev (j : Open s.right) : s.next (s.prev j)=j := by
  apply Subtype.ext
  cases hh : s.closeLeft (s.top.symm j.val) with
  | none =>
    have pv := s.prev_none j hh
    rw [s.next_none (s.prev j) (by rw [pv]; simpa using s.closeRight_none.mpr j.property),pv]
    simp
  | some c =>
    have pv := s.prev_some j c hh
    have he := s.closeLeft_some.mp hh
    rw [s.next_some (s.prev j) c (by rw [pv]; simpa using s.closeRight_some.mpr (rfl : s.right c=s.right c)),←he]
    simp

theorem prev_next (i : Open s.left) : s.prev (s.next i)=i := by
  apply Subtype.ext
  cases hh : s.closeRight (s.top i.val) with
  | none =>
    have nv := s.next_none i hh
    rw [s.prev_none (s.next i) (by rw [nv]; simpa using s.closeLeft_none.mpr i.property),nv]
    simp
  | some c =>
    have nv := s.next_some i c hh
    have he := s.closeRight_some.mp hh
    rw [s.prev_some (s.next i) c (by rw [nv]; simpa using s.closeLeft_some.mpr (rfl : s.left c=s.left c)),←he]
    simp

noncomputable def pairing : Open s.left ≃ Open s.right where
  toFun := s.next
  invFun := s.prev
  left_inv := s.prev_next
  right_inv := s.next_prev

/-- Atoms representing actual free terminals, old virtual words, and central genuine path words. -/
inductive Piece
  | start (i : Open s.left)
  | old (i : A)
  | central (c : C)
  | finish (j : Open s.right)
  deriving DecidableEq

open Piece in
noncomputable def trace (i : Open s.left) : List s.Piece :=
  match s.closeRight (s.top i.val) with
  | none => [start i,old i.val,finish (s.next i)]
  | some c => [start i,old i.val,central c,old (s.left c),finish (s.next i)]

lemma trace_nodup (i : Open s.left) : (s.trace i).Nodup := by
  unfold trace
  split
  · simp
  · simp [i.property]

/-- Every old prescribed word and every central strand occurs on exactly one new path. -/
theorem unique_piece (p : s.Piece) : ∃! i, p∈s.trace i := by
  classical
  cases p with
  | start i =>
    refine ⟨i,by dsimp only; unfold trace; split <;> simp,?_⟩
    intro j hj
    unfold trace at hj
    split at hj <;> simpa [eq_comm] using hj
  | finish b =>
    refine ⟨s.prev b,by dsimp only; unfold trace; split <;> simp [s.next_prev],?_⟩
    intro j hj
    have e : b=s.next j := by
      unfold trace at hj
      split at hj <;> simpa using hj
    rw [e,s.prev_next]
  | central c =>
    let i : Open s.left := ⟨s.top.symm (s.right c),fun t he => s.apart t c (by rw [←he]; simp)⟩
    have hit : s.closeRight (s.top i.val) = some c := s.closeRight_some.mpr (by simp [i])
    refine ⟨i,by simp [trace,hit],?_⟩
    intro j hj
    unfold trace at hj
    split at hj
    next => simp at hj
    next c' h =>
      have e : c=c' := by simpa using hj
      subst c'
      apply Subtype.ext
      exact s.top.injective (by simpa [i] using s.closeRight_some.mp h)
  | old a =>
    by_cases ha : ∃ c, a=s.left c
    · obtain ⟨c,rfl⟩ := ha
      let i : Open s.left := ⟨s.top.symm (s.right c),fun t he => s.apart t c (by rw [←he]; simp)⟩
      have hit : s.closeRight (s.top i.val)=some c := s.closeRight_some.mpr (by simp [i])
      refine ⟨i,by simp [trace,hit],?_⟩
      intro j hj
      unfold trace at hj
      split at hj
      next => simp [Ne.symm (j.property c)] at hj
      next c' h =>
        have e : c=c' := by simpa [Ne.symm (j.property c),Function.Embedding.apply_eq_iff_eq] using hj
        subst c'
        apply Subtype.ext
        exact s.top.injective (by simpa [i] using s.closeRight_some.mp h)
    · let i : Open s.left := ⟨a,fun c e => ha ⟨c,e⟩⟩
      refine ⟨i,by dsimp only; unfold trace; split <;> simp [i],?_⟩
      intro j hj
      apply Subtype.ext
      unfold trace at hj
      split at hj
      next => simpa [i,eq_comm] using hj
      next c h =>
        have no : a≠s.left c := i.property c
        exact (show a=j.val by simpa [no] using hj).symm

/-- A transition between two words is justified by their actual endpoint labels. -/
def Link (x y : List ℕ) : Prop :=
  ∀ a ∈ x.getLast?, ∀ b ∈ y.head?, (a+b).Prime

/-- Disjoint constituent words and the four sorts of prime-sum joins. -/
structure Words (s : Interface A B C) where
  word : s.Piece → List ℕ
  nonempty : ∀ p, word p ≠ []
  simple : ∀ p, (word p).Nodup
  separate : ∀ p q, p≠q → (word p).Disjoint (word q)
  edges : ∀ p, (word p).IsChain (fun x y => (x+y).Prime)
  firstEdge : ∀ i : Open s.left, Link (word (.start i)) (word (.old i.val))
  directEdge : ∀ i : Open s.left, s.closeRight (s.top i.val)=none →
    Link (word (.old i.val)) (word (.finish (s.next i)))
  enterEdge : ∀ (i : Open s.left) (c : C), s.closeRight (s.top i.val)=some c →
    Link (word (.old i.val)) (word (.central c))
  exitEdge : ∀ c, Link (word (.central c)) (word (.old (s.left c)))
  lastEdge : ∀ (i : Open s.left) (c : C), s.closeRight (s.top i.val)=some c →
    Link (word (.old (s.left c))) (word (.finish (s.next i)))

variable {s}

noncomputable def Words.row (w : Words s) (i : Open s.left) : List ℕ :=
  (s.trace i).flatMap w.word

theorem Words.row_nodup (w : Words s) (i : Open s.left) : (w.row i).Nodup :=
  List.nodup_flatMap.mpr ⟨fun p _ => w.simple p,
    (s.trace_nodup i).imp fun {p q} h => w.separate p q h⟩

theorem Words.row_chain (w : Words s) (i : Open s.left) :
    (w.row i).IsChain (fun x y => (x+y).Prime) := by
  change (((s.trace i).map w.word).flatten).IsChain _
  apply (List.isChain_flatten (by
    intro he
    obtain ⟨p,_,eq⟩ := List.mem_map.mp he
    exact w.nonempty p eq)).mpr
  constructor
  · intro l hl
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hl
    exact w.edges p
  · change ((s.trace i).map w.word).IsChain Link
    unfold trace
    split
    next h => simpa using And.intro (w.firstEdge i) (w.directEdge i h)
    next c h => simpa using And.intro (w.firstEdge i) ⟨w.enterEdge i c h,w.exitEdge c,w.lastEdge i c h⟩

theorem Words.row_head (w : Words s) (i : Open s.left) :
    (w.row i).head? = (w.word (.start i)).head? := by
  cases e : w.word (.start i) with
  | nil => exact False.elim (w.nonempty _ e)
  | cons x xs => unfold row trace; split <;> simp [e]

theorem Words.row_last (w : Words s) (i : Open s.left) :
    (w.row i).getLast? = (w.word (.finish (s.next i))).getLast? := by
  cases e : (w.word (.finish (s.next i))).getLast? with
  | none => exact False.elim (w.nonempty _ (List.getLast?_eq_none_iff.mp e))
  | some x => unfold row trace; split <;> simp [List.getLast?_append,e]

/-- The realized contraction covers all constituent vertices exactly once. -/
theorem Words.rows_cover (w : Words s) (x : ℕ) (hx : ∃ p, x∈w.word p) :
    ∃! i, x∈w.row i := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨i,hi,huniq⟩ := s.unique_piece p
  refine ⟨i,List.mem_flatMap.mpr ⟨p,hi,hp⟩,?_⟩
  intro j hj
  obtain ⟨q,hq,hxq⟩ := List.mem_flatMap.mp hj
  have e : p=q := by
    by_contra ne
    exact w.separate p q ne hp hxq
  subst q
  exact huniq j hq

end Interface

end Erdos473MatchingTransfer

end

section

/- The three-center tile repairing the prime-shell contraction. -/

namespace Erdos473RepairPermutation

def tile (k d e : ℕ) (hk : d+e≤k) : Fin k ≃ Fin k where
  toFun i := ⟨if i.val<k-d-e then i.val else if i.val<k-e then i.val+e else i.val-d, by
    split_ifs <;> omega⟩
  invFun j := ⟨if j.val<k-d-e then j.val else if j.val<k-d then j.val+d else j.val-e, by
    split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    split <;> repeat' split
    all_goals omega
  right_inv j := by
    apply Fin.ext
    dsimp
    split <;> repeat' split
    all_goals omega

def high {k d : ℕ} (h : d≤k) (i : Fin d) : Fin k := ⟨k-d+i.val,by omega⟩

lemma tile_preimage {k d e : ℕ} (hk : d+e≤k) (i : Fin d) :
    ((tile k d e hk).symm (high (by omega) i)).val=k-d-e+i.val := by
  change (if k-d+i.val<k-d-e then k-d+i.val else if k-d+i.val<k-d then k-d+i.val+d else k-d+i.val-e) = _
  split_ifs <;> omega

/-- Every edge of the repair tile is one of the three available prime reflections. -/
theorem left_edges {n u k d e : ℕ} (hn : 2*k≤n) (hk : d+e≤k)
    (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime) (r : (n+u+1+2*d+2*e).Prime) (i : Fin k) :
    (n-2*i.val+(u+1+2*d+2*((tile k d e hk) i).val)).Prime := by
  change (n-2*i.val+(u+1+2*d+2*(if i.val<k-d-e then i.val else if i.val<k-e then i.val+e else i.val-d))).Prime
  split
  · convert q using 1 <;> omega
  · split
    · convert r using 1 <;> omega
    · convert p using 1 <;> omega

lemma right_edges {n u k d : ℕ} (hn : 2*k≤n) (q : (n+u+1+2*d).Prime) (j : Fin k) :
    (n-(2*j.val+1)+(u+2+2*d+2*j.val)).Prime := by
  convert q using 1 <;> omega

/-- Among d+1 disjoint options, one avoids every mate of the d fixed terminals. -/
theorem avoiding_repair {k d : ℕ} (e : Fin (d+1) → ℕ) (bound : ∀ a, d+e a≤k)
    (sep : ∀ a b, a<b → e a+d≤e b) (M : Fin k ≃ Fin k) :
    ∃ a, ∀ i j : Fin d, M ((tile k d (e a) (bound a)).symm (high (by have := bound a; omega) i))
      ≠ high (by have := bound a; omega) j := by
  classical
  by_contra! h
  choose i j eq using h
  have inj : Function.Injective j := by
    intro a b eqj
    have he : ((tile k d (e a) (bound a)).symm (high (by have := bound a; omega) (i a))).val =
        ((tile k d (e b) (bound b)).symm (high (by have := bound b; omega) (i b))).val := by
      apply congrArg Fin.val
      apply M.injective
      rw [eq a,eq b,eqj]
    rw [tile_preimage,tile_preimage] at he
    have ha := bound a
    have hb := bound b
    have ia := (i a).isLt
    have ib := (i b).isLt
    rcases lt_trichotomy a b with ab | ab | ba
    · have s := sep a b ab; omega
    · exact ab
    · have s := sep b a ba; omega
  have z := Fintype.card_le_of_injective j inj
  simp at z

end Erdos473RepairPermutation

end

section

/- Geometric realization and iteration interface for the repaired shell contraction. -/

namespace Erdos473CleanShell

open Erdos473MatchingTransfer Erdos473RepairPermutation

/-- Paths occupying everything above the unoccupied prefix, with the prescribed top endpoints. -/
structure Boundary (N n k : ℕ) where
  pairing : Fin k ≃ Fin k
  word : Fin k → List ℕ
  head : ∀ i, (word i).head? = some (n-2*i.val)
  tail : ∀ i, (word i).getLast? = some (n-(2*(pairing i).val+1))
  simple : ∀ i, (word i).Nodup
  edges : ∀ i, (word i).IsChain (fun x y => (x+y).Prime)
  disjoint : ∀ i j, i≠j → (word i).Disjoint (word j)
  covers : ∀ x, (∃ i, x∈word i) ↔ n-2*k<x ∧ x≤N

def low {k d : ℕ} (i : Fin (k-d)) : Fin k := ⟨i.val,by omega⟩

def highEmb {k d : ℕ} (h : d≤k) : Fin d ↪ Fin k where
  toFun := high h
  inj' := fun x y e => by apply Fin.ext; have z := congrArg Fin.val e; dsimp [high] at z; omega

/-- Arrange the high targets of one parity by an arbitrary permutation of the central labels. -/
noncomputable def coords {k d : ℕ} (hd : d≤k) (π ρ M : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin d))
    (apart : ∀ r j, M (π.symm (high hd r))≠ρ.symm (high hd j)) : Interface (Fin k) (Fin k) (Fin d) where
  top := M
  left := (highEmb hd).trans π.symm.toEmbedding
  right := (σ.toEmbedding.trans (highEmb hd)).trans ρ.symm.toEmbedding
  apart i j := apart i (σ j)

section

variable {k d : ℕ} {hd : d≤k} {π ρ M : Equiv.Perm (Fin k)} {σ : Equiv.Perm (Fin d)}
  {apart : ∀ r j, M (π.symm (high hd r))≠ρ.symm (high hd j)}


lemma left_lo (i : Open (coords hd π ρ M σ apart).left) : (π i.val).val<k-d := by
  by_contra! he
  let r : Fin d := ⟨(π i.val).val-(k-d),by have := (π i.val).isLt; omega⟩
  apply i.property r
  apply π.injective
  change π i.val=π (π.symm (high hd r))
  rw [π.apply_symm_apply]
  apply Fin.ext
  dsimp [r,high]
  omega

lemma right_lo (j : Open (coords hd π ρ M σ apart).right) : (ρ j.val).val<k-d := by
  by_contra! he
  let r : Fin d := ⟨(ρ j.val).val-(k-d),by have := (ρ j.val).isLt; omega⟩
  apply j.property (σ.symm r)
  apply ρ.injective
  change ρ j.val=ρ (ρ.symm (high hd (σ (σ.symm r))))
  rw [ρ.apply_symm_apply,σ.apply_symm_apply]
  apply Fin.ext
  dsimp [r,high]
  omega

noncomputable def leftCoords : Open (coords hd π ρ M σ apart).left ≃ Fin (k-d) where
  toFun i := ⟨(π i.val).val,left_lo i⟩
  invFun i := ⟨π.symm (low i),by
    intro r e
    change π.symm (low i)=π.symm (high hd r) at e
    have z := congrArg Fin.val (π.symm.injective e)
    dsimp [low,high] at z
    omega⟩
  left_inv i := by apply Subtype.ext; exact π.symm_apply_apply i.val
  right_inv i := by
    apply Fin.ext
    change (π (π.symm (low i))).val=i.val
    rw [π.apply_symm_apply]
    rfl

noncomputable def rightCoords : Open (coords hd π ρ M σ apart).right ≃ Fin (k-d) where
  toFun j := ⟨(ρ j.val).val,right_lo j⟩
  invFun i := ⟨ρ.symm (low i),by
    intro r e
    change ρ.symm (low i)=ρ.symm (high hd (σ r)) at e
    have z := congrArg Fin.val (ρ.symm.injective e)
    dsimp [low,high] at z
    omega⟩
  left_inv i := by apply Subtype.ext; exact ρ.symm_apply_apply i.val
  right_inv i := by
    apply Fin.ext
    change (ρ (ρ.symm (low i))).val=i.val
    rw [ρ.apply_symm_apply]
    rfl

end

/-- Natural labels of the destinations after choosing a permutation for the left repairs. -/
def L (u d : ℕ) {k : ℕ} (π : Equiv.Perm (Fin k)) (i : Fin k) := u+1+2*d+2*(π i).val
def R (u d : ℕ) {k : ℕ} (ρ : Equiv.Perm (Fin k)) (j : Fin k) := u+2+2*d+2*(ρ j).val

lemma link_of {a b : ℕ} {x y : List ℕ} (ha : x.getLast?=some a) (hb : y.head?=some b)
    (pr : (a+b).Prime) : Interface.Link x y := by
  intro c hc d hd
  rw [ha] at hc
  rw [hb] at hd
  rw [Option.mem_some_iff.mp hc,Option.mem_some_iff.mp hd] at pr
  exact pr

section

variable {N n u k d : ℕ} {hd : d≤k} (π ρ : Equiv.Perm (Fin k))
  (M : Boundary N n k) (σ : Equiv.Perm (Fin d))
  (apart : ∀ r j, M.pairing (π.symm (high hd r))≠ρ.symm (high hd j))

def sw (G : Fin d → List ℕ) : (coords hd π ρ M.pairing σ apart).Piece → List ℕ
  | .start i => [L u d π i.val]
  | .old i => M.word i
  | .central c => (G c).reverse
  | .finish j => [R u d ρ j.val]

lemma left_target (r : Fin d) : L u d π ((coords hd π ρ M.pairing σ apart).left r)=u+2*k+2*r.val+1 := by
  change u+1+2*d+2*(π (π.symm (high hd r))).val=_
  rw [π.apply_symm_apply]
  dsimp [high]
  omega

lemma right_target (r : Fin d) : R u d ρ ((coords hd π ρ M.pairing σ apart).right r)=u+2*k+2+2*(σ r).val := by
  change u+2+2*d+2*(ρ (ρ.symm (high hd (σ r)))).val=_
  rw [ρ.apply_symm_apply]
  dsimp [high]
  omega

lemma left_bounds (i : Open (coords hd π ρ M.pairing σ apart).left) : u+2*d<L u d π i.val ∧ L u d π i.val≤u+2*k := by
  have h := left_lo i
  dsimp [L]
  omega

lemma right_bounds (j : Open (coords hd π ρ M.pairing σ apart).right) : u+2*d<R u d ρ j.val ∧ R u d ρ j.val≤u+2*k := by
  have h := right_lo j
  dsimp [R]
  omega

variable (G : Fin d → List ℕ)
  (gstarts : ∀ r, (G r).head?=some (u+2*k+2*r.val+1))
  (gends : ∀ r, (G r).getLast?=some (u+2*k+2+2*(σ r).val))
  (gsimple : ∀ r, (G r).Nodup) (gedges : ∀ r, (G r).IsChain (fun x y => (x+y).Prime))
  (gbounds : ∀ r x, x∈G r → u+2*k<x ∧ x≤n-2*k)
  (guniq : ∀ r s x, x∈G r → x∈G s → r=s)
  (lpr : ∀ i, (n-2*i.val+L u d π i).Prime)
  (rpr : ∀ j, (n-(2*j.val+1)+R u d ρ j).Prime)

include gbounds guniq in
lemma inject_word (order : u+2*k≤n-2*k) (p q : (coords hd π ρ M.pairing σ apart).Piece) (x : ℕ)
    (hp : x∈sw (u:=u) π ρ M σ apart G p) (hq : x∈sw (u:=u) π ρ M σ apart G q) : p=q := by
  have freshL (i : Open (coords hd π ρ M.pairing σ apart).left) (h : x=L u d π i.val) : x≤u+2*k := h ▸ (left_bounds (u:=u) π ρ M σ apart i).2
  have freshR (j : Open (coords hd π ρ M.pairing σ apart).right) (h : x=R u d ρ j.val) : x≤u+2*k := h ▸ (right_bounds (u:=u) π ρ M σ apart j).2
  have oldB (i : Fin k) (h : x∈M.word i) : n-2*k<x := ((M.covers x).mp ⟨i,h⟩).1
  have nc (i : Fin d) (h : x∈G i) := gbounds i x h
  cases p <;> cases q <;> simp only [sw,List.mem_singleton,List.mem_reverse] at hp hq
  case start.start i j =>
    congr 1
    apply Subtype.ext
    apply π.injective
    apply Fin.ext
    dsimp [L] at hp hq
    omega
  case start.old i j => have := freshL i hp; have := oldB j hq; omega
  case start.central i j => have := freshL i hp; have := nc j hq; omega
  case start.finish i j => dsimp [L] at hp; dsimp [R] at hq; omega
  case old.start i j => have := oldB i hp; have := freshL j hq; omega
  case old.old i j =>
    congr 1
    by_contra h
    exact M.disjoint i j h hp hq
  case old.central i j => have := oldB i hp; have := nc j hq; omega
  case old.finish i j => have := oldB i hp; have := freshR j hq; omega
  case central.start i j => have := nc i hp; have := freshL j hq; omega
  case central.old i j => have := nc i hp; have := oldB j hq; omega
  case central.central i j => exact congrArg Interface.Piece.central (guniq i j x hp hq)
  case central.finish i j => have := nc i hp; have := freshR j hq; omega
  case finish.start i j => dsimp [R] at hp; dsimp [L] at hq; omega
  case finish.old i j => have := freshR i hp; have := oldB j hq; omega
  case finish.central i j => have := freshR i hp; have := nc j hq; omega
  case finish.finish i j =>
    congr 1
    apply Subtype.ext
    apply ρ.injective
    apply Fin.ext
    dsimp [R] at hp hq
    omega

noncomputable def words (order : u+2*k≤n-2*k) : Interface.Words (coords hd π ρ M.pairing σ apart) where
  word := sw (u:=u) π ρ M σ apart G
  nonempty p := by
    cases p with
    | start i => simp [sw]
    | finish j => simp [sw]
    | old i => intro e; have h := M.head i; change M.word i=[] at e; simp [e] at h
    | central r => intro e; have h := gstarts r; simp [sw] at e; simp [e] at h
  simple p := by
    cases p with
    | start i => simp [sw]
    | finish j => simp [sw]
    | old i => exact M.simple i
    | central r => simpa [sw] using gsimple r
  separate p q ne x hp hq := ne (inject_word π ρ M σ apart G gbounds guniq order p q x hp hq)
  edges p := by
    cases p with
    | start i => simp [sw]
    | finish j => simp [sw]
    | old i => exact M.edges i
    | central r =>
      change (G r).reverse.IsChain _
      rw [List.isChain_reverse]
      simpa only [Nat.add_comm] using gedges r
  firstEdge i := link_of (a:=L u d π i.val) rfl (M.head i.val) (by rw [Nat.add_comm]; exact lpr i.val)
  directEdge i h := link_of (b:=R u d ρ ((coords hd π ρ M.pairing σ apart).next i).val) (M.tail i.val) rfl (by
    change (n-(2*(M.pairing i.val).val+1)+R u d ρ ((coords hd π ρ M.pairing σ apart).next i).val).Prime
    rw [(coords hd π ρ M.pairing σ apart).next_none i h]
    exact rpr _)
  enterEdge i c h := link_of (b := u+2*k+2+2*(σ c).val) (M.tail i.val) (by simpa [sw] using gends c) (by
    have eq := (coords hd π ρ M.pairing σ apart).closeRight_some.mp h
    change M.pairing i.val=(coords hd π ρ M.pairing σ apart).right c at eq
    rw [←right_target π ρ M σ apart c,←eq]
    exact rpr _)
  exitEdge c := link_of (a := u+2*k+2*c.val+1) (by simpa [sw] using gstarts c) (M.head ((coords hd π ρ M.pairing σ apart).left c)) (by
    rw [←left_target π ρ M σ apart c,Nat.add_comm]
    exact lpr _)
  lastEdge i c h := link_of (b:=R u d ρ ((coords hd π ρ M.pairing σ apart).next i).val) (M.tail ((coords hd π ρ M.pairing σ apart).left c)) rfl (by
    change (n-(2*(M.pairing ((coords hd π ρ M.pairing σ apart).left c)).val+1)+R u d ρ ((coords hd π ρ M.pairing σ apart).next i).val).Prime
    rw [(coords hd π ρ M.pairing σ apart).next_some i c h]
    exact rpr _)

include gbounds in
lemma support (hN : n≤N) (order : u+2*k≤n-2*k)
    (gcover : ∀ x, u+2*k<x ∧ x≤n-2*k → ∃ r, x∈G r) (x : ℕ) :
    (∃ p : (coords hd π ρ M.pairing σ apart).Piece, x∈sw (u:=u) π ρ M σ apart G p) ↔ u+2*d<x ∧ x≤N := by
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | start i => obtain rfl := List.mem_singleton.mp hp; have := left_bounds (u:=u) π ρ M σ apart i; omega
    | finish j => obtain rfl := List.mem_singleton.mp hp; have := right_bounds (u:=u) π ρ M σ apart j; omega
    | old i => have := (M.covers _).mp ⟨i,hp⟩; omega
    | central r => have := gbounds r x (List.mem_reverse.mp hp); omega
  · intro hx
    by_cases small : x≤u+2*k
    · let i : Fin (k-d) := ⟨(x-(u+2*d+1))/2,by omega⟩
      by_cases even : (x-(u+2*d+1))%2=0
      · let l := (leftCoords (hd:=hd) (π:=π) (ρ:=ρ) (M:=M.pairing) (σ:=σ) (apart:=apart)).symm i
        refine ⟨.start l,List.mem_singleton.mpr ?_⟩
        have e : (π l.val).val=i.val := congrArg Fin.val (leftCoords.apply_symm_apply i)
        dsimp [L]
        rw [e]
        dsimp [i]
        omega
      · let j := (rightCoords (hd:=hd) (π:=π) (ρ:=ρ) (M:=M.pairing) (σ:=σ) (apart:=apart)).symm i
        refine ⟨.finish j,List.mem_singleton.mpr ?_⟩
        have e : (ρ j.val).val=i.val := congrArg Fin.val (rightCoords.apply_symm_apply i)
        dsimp [R]
        rw [e]
        dsimp [i]
        omega
    by_cases central : x≤n-2*k
    · obtain ⟨r,hr⟩ := gcover x ⟨by omega,central⟩
      exact ⟨.central r,List.mem_reverse.mpr hr⟩
    · obtain ⟨i,hi⟩ := (M.covers x).mpr ⟨by omega,hx.2⟩
      exact ⟨.old i,hi⟩

noncomputable def assemble (hN : n≤N) (order : u+2*k≤n-2*k)
    (gcover : ∀ x, u+2*k<x ∧ x≤n-2*k → ∃ r, x∈G r) : Boundary N (u+2*k) (k-d) := by
  let w := words π ρ M σ apart G gstarts gends gsimple gedges gbounds guniq lpr rpr order
  let lc := leftCoords (hd:=hd) (π:=π) (ρ:=ρ) (M:=M.pairing) (σ:=σ) (apart:=apart)
  let rc := rightCoords (hd:=hd) (π:=π) (ρ:=ρ) (M:=M.pairing) (σ:=σ) (apart:=apart)
  let ξ := Fin.revPerm.trans (rc.symm.trans (coords hd π ρ M.pairing σ apart).pairing.symm)
  let perm := ξ.trans (lc.trans Fin.revPerm)
  refine ⟨perm,fun i => (w.row (ξ i)).reverse,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [List.head?_reverse,w.row_last]
    change some (R u d ρ ((coords hd π ρ M.pairing σ apart).next (ξ i)).val)=some (u+2*k-2*i.val)
    apply congrArg some
    have a : rc ((coords hd π ρ M.pairing σ apart).next (ξ i))=i.rev := by
      change rc ((coords hd π ρ M.pairing σ apart).pairing ((coords hd π ρ M.pairing σ apart).pairing.symm (rc.symm i.rev)))=i.rev
      simp
    have b : (ρ ((coords hd π ρ M.pairing σ apart).next (ξ i)).val).val=i.rev.val := congrArg Fin.val a
    dsimp [R]
    rw [b]
    change u+2+2*d+2*(k-d-(i.val+1))=_
    omega
  · intro i
    rw [List.getLast?_reverse,w.row_head]
    change some (L u d π (ξ i).val) = some (u+2*k-(2*(perm i).val+1))
    apply congrArg some
    have a : (perm i).val=k-d-((π (ξ i).val).val+1) := rfl
    have b := left_lo (ξ i)
    dsimp [L]
    rw [a]
    omega
  · intro i
    simpa only [List.nodup_reverse] using w.row_nodup (ξ i)
  · intro i
    rw [List.isChain_reverse]
    simpa only [Nat.add_comm] using w.row_chain (ξ i)
  · intro i j ne x hi hj
    have hi' := List.mem_reverse.mp hi
    have hj' := List.mem_reverse.mp hj
    obtain ⟨p,_,hx⟩ := List.mem_flatMap.mp hi'
    have uq := w.rows_cover x ⟨p,hx⟩
    exact ne (ξ.injective (uq.unique hi' hj'))
  · intro x
    have hsup := support π ρ M σ apart G gbounds hN order gcover x
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨p,_,hx⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hi)
      have h := hsup.mp ⟨p,hx⟩
      omega
    · intro h
      obtain ⟨p,hp⟩ := hsup.mpr (by omega)
      obtain ⟨i,hi,_⟩ := w.rows_cover x ⟨p,hp⟩
      exact ⟨ξ.symm i,List.mem_reverse.mpr (by simpa using hi)⟩

end

/-- Clean contraction for any permutation of the left attachments whose central preimages avoid
the old mates of the right central preimages. Identity gives the unrepaired all-q transfer. -/
theorem contract_permuted {N n u t k d : ℕ} (old : Boundary N n k) (hN : n≤N)
    (size : n=u+2*t) (hd : 0<d) (dk : d≤k) (room : 2*k+d≤t)
    (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime) (π ρ : Equiv.Perm (Fin k))
    (lpr : ∀ i, (n-2*i.val+L u d π i).Prime)
    (rpr : ∀ j, (n-(2*j.val+1)+R u d ρ j).Prime)
    (away : ∀ r j, old.pairing (π.symm (high dk r))≠ρ.symm (high dk j)) :
    Nonempty (Boundary N (u+2*k) (k-d)) := by
  let length := t-2*k
  have rh : d≤length := by dsimp [length]; omega
  have eq : u+2*k+2*length=n-2*k := by dsimp [length]; omega
  have pe : 2*(u+2*k)+2*length+1=n+u+1 := by dsimp [length]; omega
  obtain ⟨g,hs,hu⟩ := Erdos473Shell.shell_decomposition (u+2*k) length d hd rh
    (pe ▸ p) (by simpa only [pe] using q)
  let f (r : Fin d) : Fin d := ⟨(length-1-r.val)%d,Nat.mod_lt _ hd⟩
  have boundG (r : Fin d) (x : ℕ) (h : x∈g r) : u+2*k<x ∧ x≤n-2*k := by
    simpa only [←eq] using (hs r).2.2.2.2 x h
  have uniqueG (a b : Fin d) (x : ℕ) (ha : x∈g a) (hb : x∈g b) : a=b :=
    (hu x ((hs a).2.2.2.2 x ha)).unique ha hb
  have inj : Function.Injective f := by
    intro a b h
    have e := congrArg Fin.val h
    change (length-1-a.val)%d=(length-1-b.val)%d at e
    have la := List.mem_of_getLast? (hs a).2.2.2.1
    have lb := List.mem_of_getLast? (hs b).2.2.2.1
    rw [e] at la
    exact uniqueG a b _ la lb
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  exact ⟨assemble π ρ old σ away g (fun r => (hs r).2.2.1) (fun r => (hs r).2.2.2.1)
    (fun r => (hs r).1) (fun r => (hs r).2.1) boundG uniqueG lpr
    rpr hN (by omega) (fun x hx => by
      have h := hu x (by simpa only [eq] using hx)
      exact h.exists)⟩

/-- The d+1 genuine repair centers give clean contraction for every input boundary. -/
theorem contract {N n u t k d : ℕ} (old : Boundary N n k) (hN : n≤N)
    (size : n=u+2*t) (hd : 0<d) (room : 2*k+d≤t)
    (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime)
    (e : Fin (d+1) → ℕ) (bound : ∀ a, d+e a≤k)
    (separated : ∀ a b, a<b → e a+d≤e b) (r : ∀ a, (n+u+1+2*d+2*e a).Prime) :
    Nonempty (Boundary N (u+2*k) (k-d)) := by
  obtain ⟨a,away⟩ := avoiding_repair e bound separated old.pairing
  have dk : d≤k := by have := bound a; omega
  exact contract_permuted old hN size hd dk room p q (tile k d (e a) (bound a)) (Equiv.refl _)
    (left_edges (by omega : 2*k≤n) (bound a) p q (r a)) (right_edges (by omega : 2*k≤n) q) away

end Erdos473CleanShell

end

section

/- Compressed schedules for arbitrary virtual matchings with two or three strands. -/

namespace Erdos473MatchingSchedule

def ends (n : ℕ) (pm : List ℕ) (i : ℕ) : ℕ × ℕ :=
  let u := n-2*pm.length
  if i<u then (i+1,i+1)
  else (n-2*(i-u),n-(2*pm[i-u]?.getD 0+1))

def first (n : ℕ) (pm : List ℕ) (i : ℕ × Bool) : ℕ :=
  if i.2 then (ends n pm i.1).2 else (ends n pm i.1).1

def last (n : ℕ) (pm : List ℕ) (i : ℕ × Bool) : ℕ :=
  if i.2 then (ends n pm i.1).1 else (ends n pm i.1).2

def Schedule (n : ℕ) (pm : List ℕ) (s : List (ℕ × Bool)) : Prop :=
  (s.map Prod.fst).Perm (List.range (n-pm.length)) ∧
    s.IsChain (fun x y => (last n pm x + first n pm y).Prime)

instance (n : ℕ) (pm : List ℕ) (s : List (ℕ × Bool)) : Decidable (Schedule n pm s) := by
  unfold Schedule; infer_instance


def choices : Array (List ℕ) := #[[],[0],[0,1],[1,0],[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def packed : Array (Array ℕ) := #[
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[256,1,0,0,0,0,0,0,0,0],
#[65792,384,0,0,0,0,0,0,0,0],
#[4260608,82176,131,385,0,0,0,0,0,0],
#[2151744256,14745856,49792,49792,0,0,0,0,0,0],
#[207236498688,2420179712,10518535,14762240,17027,17027,49285,82051,82305,49793],
#[35531203346688,139072766208,1897988352,2430664960,6374272,14729856,10535808,6406784,10535808,14762368],
#[7916553525986560,57381841143040,312194695936,69812273920,1889681664,1361166592,1357005056,2430681344,1898004736,2430681344],
#[296182253644546304,8479780504666368,48517588582656,57313677410560,312205181184,243489898752,311139827968,379855110400,380387787008,312205181184],
#[19603061353427962112,439175800282023168,7384527328642304,7344879143355648,39963869643520,39652235100928,48691243188992,40032052249344,48448323928832,57554981946112],
#[23704650494982320554240,148008612182446178560,1090469590980428032,582156809884729600,2278637753729280,2278706469011712,7336151788683520,8462051158655232,7336151788683520,8462051158655232],
#[325972706205587820645120,2509770596646465374464,157810643481334580480,129704813417774384384,1090460586048963840,937910392506795264,1088257233990583552,1226140631219553536,148693761757758720,1084259787144905984],
#[158081384330940293780406528,625824684826390109094144,22542653726538479042816,24903835842073394807040,111121289788358983936,176112203776712048896,157379467865151832320,139218733221478990080,139580107645526278400,176477527579390181632],
#[15322242330026231838869162752,486304634540485885839936256,3185348538401237573372160,3175940047093844142000384,20126274306431904957696,20126274381127304217856,22487457613766033802496,24848639729300949566720,22487457547867545273600,20199762365679545926912],
#[1332180359452527966407256113408,67159158677679181323546460416,80105559801893122054816000,80121063061974325179711744,3187691269295965810589952,2876051471668108255691008,621139210701817671450880,2898390340190021030641920,621167958809535966216448,2876051981635105104986368],
#[90018359521011523443842017726208,3218916112960605185127454280448,15168875140573421143981165312,5340736818477474853561699072,409681857718304155057195264,445205878179365072729737472,407110704412450333479078144,445205952256788220648556800,447009786138536475147569408,445796137956960304506276096],
#[42598165514328357857976476666167552,1258841731128138149002287780397312,3847597147918501991472351740160,9220526204300141311603119554816,10253511654868115189427077376,10253511673313733363229786368,10253511655145623472337846528,66928867681205690570595631360,10253511655154093765765103872,66928867681214160864022888704],
#[14684227507956235468754286466231046400,52906987859273799209131762876878592,1179598442234020685753205714520832,86235061813142437348259752250112,7994811413308605629841681877760,7928156388715778649365302938368,8628925970083051765945174526720,683614312765252408665467718400,683614312765261987026116479744,1941131706107391078789296622336],
#[2736984859785728257352255962929368072448,2814717439199855028422906725800608000,21826443009292666881465452239192320,171674801375277887797295375188427008,331520694330112035719884573049088,331520691312539738801539842900224,1258811866446770661241608009482496,1266096096330589594021484254527744,1105084586303667679279847422886144,1266105768950757215408710532530432],
#[24169456909148223851740536423972231057664,191601198674237674358847076744663535872,21964070483044995941795235507424268032,1474860812141030766986322740716310272,162139543465066637159899154497014528,161212279701143362911878750838852352,161212222581206978417372502570781440,172605266974093958665413847790603008,32133071590294085327448564262488832,172079781353386022747075861364738816],
#[5990693792354967391243301459390205033840896,45789361045083299337834468858624603521280,3161018897049291690317312694389196718336,697866695103031701731925361906600640768,2794879336373532289978266715607728384,5389774725209066317206031826847990016,2794885322937018894766329865959833856,23422780133894236026803602011145568512,23433006261539293650879416200757444864,2793784705189763592282481544453882112],
#[5385829034762956437383090854322441862724587776,8758274106239747592021392279723228782530816,403085934017659095484649639336950884339968,24526442731506585017545294832827071860992,2830622825576572237748722795314614963968,2808804713743322443757285109815580888832,188921969702106843003952667668101795584,2831931769915139606583484779397338173184,188922134496684258746175588103645892352,2999414494838757519010447376805657644800],
#[372210915456054938629045438008097960390593872128,3615597668199321211672084722363675412091502848,54804874492073483262795786104598599360250112,54533825057724111893980922470597672292516096,46116331054397117632296395513387094114560,219678209783363833017794491823366349521152,219660336848642964859356332235059028820224,219678250832455280169261820216207124988160,46132914478544038166031248219145775874304,403254606271406937577454024751260440723712],
#[76638584867542946597536179244696192977899989701888,1029430299485955609637587609135541460063893197056,7691187469841073317431917654939894429960769792,2525583582574473284320283905830337033814806784,54382591555691092141734296194728133279224064,52017115281162443693820570146674029856674048,54761152365820646720047618185978324713607424,57548745437829219355881187765084853902102784,54805718541217164596415049702277282139345152,54805718541217164596415049702277282139345152],
#[18047176397095950700851249452517924959262931709198592,105738927673353137546659687264339490382713159418112,989991605491981709990331858138711749194286760192,984112766349418047075160689241692526307430760704,7331699978336690818631286162680574766607696128,2183113175354111740058733900623555925484437760,6974886780295968644794711839411777813577400576,6974886780467669071599813000703835042365243648,7015240354571414066640001171209081906054758656,7018213246038549833680512821700156576510705920],
#[687005334724094343504567651872589645273271014466458880,5354991307588571588897299221407639399572367682508032,132224533476230921062316670573821404819804502757632,138070540028606460484543456676522287048053038911744,937395589056851335546137657481769753982154182912,689369394218683094191965815328550477710091227392,938103618318027192520832139724598211336346931456,143501442704377982925967007176766852508581761280,1029447468617571889852303201966266686128257110272,143501442687632499867739162355790624256228987136],
#[26929507050244195893381214428626703111905264355225960704,400428666201574789199957974414171194334669444408279296,1550270057618791388776608870873958437143970467807488,18450686780676286243975362910198089782926192172073216,138414495265942460382401455748242212748431444279552,138113700224534628793487723087659755338062019297536,93765928378671178559660028229707109864988947906816,93772909522785086813558134702294351831390376034560,138113700224561702155010857628711967336737377222912,138371173301036667224452796714683916007338714726656],
#[14344451668739030146911116151745445646659539755434846064896,87936683943614753343946537358212750633360897705804764416,685438887787972596874494653686158382573499701484786944,1831817381471059952773387154738772481991840238846285056,6839969732526742777477074465771221219239375389085952,2327400036020779094946153856636565524685466978357504,6840788922701335427339135792119969657159310969164032,865531580290287703711493318030617949109143749742848,17591550406989800878816860253813662763498467661844736,16980415408629931689863807468898967949678207740023040],
#[444203708454433609682050886299603628354480833344186736312576,9698783446307062663819411287865122298650827392740028645632,221737491289057809330427465423347060342782058322675237120,148765896274272553070672402577626252937897156027517370624,1350805499124072133641121055638962371384376935294959872,2457469356281298204750985116731674139970522501186322688,2455948554964020628279527294522429711293238283564744960,2455948554964020628279527294522429711293238283564744960,1350708997787739833757121835906048957505550016087326976,198440413381754621375079384036497771336227924897956096],
#[31371582605704190657068954684285135611653231611973970759452928,2645861982322483977876567139401563031055277212333175239741696,11255895544782688428025156862980870481622189198697696531712,43243011113628114330056697981382588168426043432712435602688,325384463710401396505490594409766162275336216347058312448,13237680334229556471082167298708447261661529474805323008,13237621600132416751709478758136423267918787942860133632,160725826009360216235114117468263757200928432703807476992,234472624828298461548143372140156573492159521199417922816,87736177678459635248867166764091772717610652064555406592],
#[59830768123796475352073478008504013429398181427594904697217876224,107890986127336006977868134758193850537384302029953086098637056,1621088449700705148560787164975693872443820584410667656478976,441164383761879930660754492249530348100922969950328351162624,40342574851310961266212421514903865216056013852567029809408,41637053866210556100422526133491549589356969690170479214848,40312208501566545581745237689521551882372526924344196727040,25269897459947376041452964947777868124954488920216024252672,12814108264756040565709122441541840427689842074278873923840,28384364691614931152041938530682996680817691853730997731584],
#[3041693482238363327124938556716605060808397580663296697812652264192,89166421788026947850940014249664566585922879093616171924586563840,738691221516467303161000645229165166294510346416744507587825920,30954229483682168200040107022553657626808260287832849853583616,5367891864256717063942436877554167334501310508630532130280704,640400982042684480137742635612304871285120129419188401018112,1440754630767254312737287880582881950491775426244255743677696,5748427859047907354706934981825601512251469237758487481750784,1440754611727746542452853418927309656317014390228665464198400,5742199797193035934837958744662010397842697634205716780881152],
#[1193412852320198476203139726800175101489254350350056251559161415729408,8494305658509885859693959511997412841150347003716984183074948251904,7282357743714396187225576224033049194260127349301970551161356544,7282189035000019769747709821428247409752627029260991575232479488,738717714629688197327784714161438265634160196951536857881837824,158932416992859612129867244567899020556913132863953909920366848,158932514505728124580508086934279010952339647749840444685353216,708294398981712436957803410121478824909360212270567950857863424,104296523488054039770969596331648445884576561768078402374140160,158932416992860732808169667738784944069293780633349814846554368],
#[91132696054130798549484893890833594894589173979344773674246147288731392,389277373695156641469421990612557520173154178558194306907330941422336,513732518083866134961969373118949806886290612110937911752690698496,13312234957656957470101387536281552261787453367888780101218742765824,30087322786403588314491477555545755494419909670193159661635457280,30087634917818897322732361072760965397681537211342725428462670080,94028816974131409797302023641106520665615792166458729450225750272,69474190035830341812432666882956994137297517615678758090986934528,62943195202717377362567935434871055537187190165836902593976209664,43352602644852148677578767035762227798418255516546881912922312960],
#[23073298419193864209955660535163229095638867987558460178282346215998357760,84277659335370716916107279958244064582023144992927642987731348857159936,442840094143595172554327296046847446734383469038110220051079551123712,335775161613198581315900892382546951932194820801402978438565868732672,12466937528105573492494491022874693901574960910847347930132237910272,2557427280799103611049123777467305738565901782018276543083020419328,13289328650866905495723595531442617017905685293976947850336040517888,13369880621208460811038702139866755216622109699641005797895639531776,13366589612091391610611901419423540528666078146262249954680375214336,13329128064960996799231565618404959837994433422207539468496622452992],
#[1040777743632782971070713543399803460013644649151417245413024759261654357248,11664985094928742214334066418026700146813353418011529746165523903437737728,132333126069718967254190696049640274560086525551031989254291061756594944,215032988962073242383318652886751744199124329407745903821953779735137024,65757762515602120807505864201972166052086308627152031949032247200000,1757885967914391835762311634839856022339008381642304674008617913092352,65757762515602120807505864201972203611915665384773715380672596740352,1752910112391126820834577122022502133297900973258359761266070232697088,65738115370813811101922324067175247969672731331646791363687826524416,1752910112391126069552586990631387120917706217155216119994318730758400],
#[292998188373419108031077028955969013747527823451010142839617534566899768623360,932082205673959582994561256463103157926120985069068119574949811049097462016,17813844163220739489431967946324297495369569926631080916411001986133917952,17813844163220739489452528209026308787089884687638953029186524443392737536,217740785080634243140083815737814327552169703628746795127215669208023296,125484881631758782588506878526968438234723945655719307489623771729232128,42979220470973038804634642866033915315618998062606819267951750628114688,42979220470973038818032245126642162496544618785437199972898376065614080,166566208848007380584625533594889205340973726508948245551174680956502272,42979220317933190972248166806318989941673385788830114597537672705474816],
#[17112258393903005392881681235994029718654585418824551048558224598855656795413248,249250151938015186910142762484462858125326294969311451510439821333683742840064,1493159184191721921451697864478923040312681576373643368554837048125550563072,2168012483686725226719943975183364919121247487756741309684314327227383746304,13418803419800338074306222323853985596218552028402188289894844564242565888,30514242073160387508111253227270209894187657072191814397808031801479924480,29699510813402804727374159772930043601618503809641046408879416748957371136,29833617509614437185234244251344936280167805042388612228678996675061222144,29754293424674116291780585811102350992310126385734232473863537858692909824,4624989071006228790471406976274364939720835089870956228973306558613162752],
#[2417971681385217565706647094840246707707812988694538129952693876111939943910736128,26299510829437246076005287388108913395566051833765969615967882868846098857328896,321053897689308455568294614081598831261065254009414096194179827523575410721024,321053897689308455568294614080351012558729163010240825961473092998344563360000,1156554174019971934711026755318187158782763931109155079004679660981095104768,1156554173923577965521686517536262160012736341596129450416280703665764696320,3797155686265657968210511764056451864141172626624690064831463403898912243968,3797155686368633955482227868662351518200029919545710913850931164152966545664,479769568552054470012583698552023212381518037350152318161094781506549580032,4033829730105754957607729011850876437430027482859925621326711613916082733312],
#[279414909238758871396346337484147609173995995803065294313769501444945692659013588224,778428863419770138906248429714870183443822088652210150373246417460616472056699648,67666935968959862705152529575372282271198975952764341161410138307068903532598528,28137824214789086740136332510191053741222185137767873734278290415792320550606080,133689057193202776289835172759497370951606719487829477617540665162891266494208,277505598418765622603194616632039017705981154178152005228310450966650098683648,499721021350380281942063077903453768061041588361757085596613751720543191961344,499720980153910248036564868578656958335321321174993548548725926766776628416256,503379326352197510703177454443060860414664701345409384644630668196153013964544,47052200702016752254619698336102063054966140191484896072176742521570597408512],
#[70275699420939290789417302437525995951093883013127568230881150712084490614181523685632,69497966901360344537458413298980315735764285634484224527657481783065283724959154432,2896286733407493963954842227286020162069005999857892013875314889120231811652780288,3366337386169390118562569228373070133801594328542162656504665652049950082794520832,15274128511545837861808204743258357923077791884206883651025960397644808344699136,4184354373787856584164868485100554968328467945691342050448764126787546169082112,68000606080522664201692815873701146046071688854371390987889473593085797016928512,67712736758322248764652915829611445366648359863483267507850411580382807606296832,52122067270587403864062243048901581552459382375615206675094344360514240402555136,69565387540789885685465055345065498153716201716189975326573917646654388524679424],
#[1640439714225309989117078982304712565502888269433734402541409468383964926393603189772544,20527299259149768673756784003570200092787532796455862242514644644202819764721851503872,584342841659718884080135285115240354056310571603786780863149617436980537813807209216,584342841659718884080135285118452957357931481833562633530089785484413720073896794880,1241713461699031121717703704323470012159068550083592577889437618344607205221274880,9132320261898491792933638188692579805264996630771893671153388383286854595511915776,8669123619670075835341435459188576042895113157867605540338167488746295883926672640,1719556174483796764748211593620336865045709826816046537417841452287404128405624064,9132320261898489213094630585912693212182714305978036726007233770698107205859218688,1241713461699031121115291955919151900815397896917912259647297152127095230117254400],
#[145747798882672874430218298979882613292980502776169398741977045088355349784158574860108032,11055004689557625759475798837515693020038381454105775135702955048395975472249812588232960,39621841384110665700484273771909547031485047002269733477051999541712472328922320208128,109492853280323063625419994246718233792785261705407547667787875095987668588468776861952,245920270398337109606291339833710160890169861427315642729527854842247538041124552960,310430735946721834692705657380158389617050268071603536134509619157019815393171603712,430891186303142796713604469303277343355887730491447604818667237031669676863161630976,310430734586207865884882953942495065127437385727705544746763241453292896985050251520,430891185429688836922355651795540411882466351079134766966991548700674272176300884224,129735732387792226464964998154518497062408079870614671314550457015209963001641173248],
#[10576675053959082514882711538438050364892632862415774098700907638135870536707572661242893568,209976283420839678606986090241241052740270866978515240226296530478744696134686301472559360,20231439818510765941883725653391630746570095996215801556473565791551872859987676261192960,20146631595559895059217371478441268216294755565000042265516152180354353041525357293016320,12750955055787231951776974154475780707505284837147114377423397761510255832940652600064,12750954682593620226304739147735256594239845677872422237076303349546405246406113172224,12750955055790972698316268104420400237874910180045821188665598607642779275732489673472,35888276443126391585588938954496977978587359034007269255044921616902751955218151840512,12750955053597383911456786768245665055705399030753111853718907517652829105703032003328,35888276443126391585589284265621234168075872728848445173479888602024596668675430882048],
#[4475510880901517539907599382002583271921348787573681629575592055186958855024169954654033412352,213827269589491158147789131957906270372996444736695045982400342454447581172944894511195160832,273163263117897301057018907388248963919405193631025910253002145004209502875380653935624448,1797956300270403633082086537719349770224783843709210743968561354174653248023035992647467264,5070488926519031010131374309884631943410527001762954849389992367663475865784586533994752,5070488948576302061953975612145746902080895307945997405262802060916866725685664202490112,19806667811184905917281288714710336470637262240626624029880885070788166348737866373923072,14015085219881352152539898520553057623114788026079751434273532661017057107798765809041664,19792550070967121390081544356303259036945363628782183013468687211738734234200034341683456,5070488926519031010131374309884631971266981187465995162202386018648614110725833704997120],
#[1245665079548497369153274147316974292915855171840510981297425253006600541475307375360630665580800,26335263617708253559847374850687272657050286046858594492770102699281265026940454566005853197568,173025360024382358908427226803394040542064383143145623696582988244522047598031937041760129280,26873972567795335943750863514012867592985957785354422113999088737852375798408096130156073216,2109750446853309291467344235296878324908478352132339319912994112817338666837012637158675712,2642426218455155354147390929761383315604452237711727934390317882451369141280168761176036608,2366292194233135263528309425753492475687275934809653304845344112303940837970850240117544192,2642426218492118372705087095347952720460413451582160772481056905999112022318461842977133824,2645395524302809057339364916888502539172475916168569139243620452364234064960747343588824320,2653281671029830730590938430215768595847545625205381042041291862218213235438052937337869568],
#[38589960815597727808343549497202734094678487458785477216182717589332768816545832248342901522039040,312059222670674219578944547796576191557837124679455240647805735943709732052334623123122809078016,2387931959535123435226003924608079898646027100189861641192717176985318913501346223819733401856,2387931959533689293677553849804517517622128100159597487797097278325282629902528821489745068288,147368955320675617705779907753056364614896221071363915119414391601285892773174217051447558400,34961944209636254613622288377129707787577012798000876672457513029659866632925262213397938432,355595656941513248373806945869979978142969148330504962842667742102287419406198034958010614016,147378824544668103801596503683530067574929337526170457185264764114018552308927245351260061952,349066358542506204814495059617791683061425202873954392325902388267351825277701143875120070912,346442904497039034708915668535629135123022295594767772690844171717482828254642069509721882880],
#[94496235488897628789890103245585975253886960523913729992656175028024229625763983289156534360764451072,430682075084998790279791764170493917425577063657873076976352037847649818127039814355383791586251008,173190975616492563897612591823815835277157432729878409285133935161690248766381348819639779005696,173190975617222487582670793245872298319332422840742688068020471623190090352639155596406901249280,22147246083120941940278685085175579690359749378448342117936565571848691319231429348570721030400,1370105720576790488228983947007826312337607107897676860944025938353229848939193196862219079936,9680204982028254788617482448217835734266799577315449967113081417321249941754048190143795433728,13771580744506821532089665205698411600735758099489370858121745863016588942667541654205346730240,5494088107860861516453233706159358918130021562537654186101955391319596285265637002244081717504,3440251560972075826877474678555298443184385886935352406097409577705351419471294296373386678528],
#[1222849549393660172865690857576265570483934226422683848047753080979637153565884117331516826458978124032,4939514984396509159467974335436204209958483636271884997771313229856795680714799955574275401839935744,39930983097466807994701057814972784315574501107285328236396634303392569370404316244017577828155648,210308973438982365105055992987602189299938636112321578309857789013805506406652663605351843464872192,2431391203550533032164297792357327420916380792682876269314539069672480697821901131481293612187904,3503475345453136329126985092665034001814154426008567655331096411592714928444442085221149933895936,5813791465419249363012049856798181032197465686422014838245960618317573997825560034179128585421056,2431341671435388080691481810133073422386523417707380255369250431897232049108463166626868432535808,305655290820312188975529413324694373615609316226467262001361945915728179047615502725621042184448,577122481186452907587422738466819845578741991450556716095561180147105516785372804231422232559872],
#[830396881921271536642103859219680104374234367122297746402562302613030001839977529237368784628015897645312,13651042291782787374942468249764255877140753035123522272752356968932547469294599399241644955583254235392,2942482865147562743939524167228269878412076747884394545480017467135239795336436124387749369473470720,102137840777495053273601145325139887406347955456814772593474752442634069883523324071390603011020099840,22168446019863979000127526724090459094052578321708454352499754705819356451374069221138905352967424,22168444878934724455557521894191842289806955962192841589038260981770775332849465739183882045560064,22168444878911048178894434231528412410454364660816329452544366198079614317240791938275109063169280,22168444878911048178894434231528412410454364660816329451601586326739500704347975331538082443367680,22168444878911048178894434396944549404148920851472589997591111964466247621500412275144843185427712,124155601906023772198846426139373264325164079637480745426541824595847887997467689907119997091124480],
#[47565522898108482331387382007814955727245007217162518506018945515958721185551647698601717887810760101921024,727720554105233136055673122745767017271410927499337796464352889504048554460602592481471305891927523983616,2836933505563327144232152307988965278168022887216776474091041677702537954481431582891329749336810979584,2836933499175182276545074054888873201493917181272826607158049943229354527285403265116041463926690808064,44108690327652149671044858067887243861284920820546822477055152908174886103045034626526600300779143424,5114373841072566277740675555665737760285971143784947361362879677709529907773291719901566486959227136,5114373841059889171966315138777468511449459664957909314840020317569977218319600466441186222254981376,52957033639649706974220309680917346037004804820835985467476553833134859465726522829336383918532067584,44108953168823156698340227122076731110109080851142352221454202015974788505255252227401760841884107008,9385826692301148806120024209279592625338585903738751900930795217896426005799086636521910084211966208],
#[5506229356213549852712293442651112122341767487992924862583536036391309139540188096531172667411957044727715072,88595124314713694928342608486179338513856382339026624296186177184591425021572086770792094183494561602801920,549356972901595414493382097525117640865365971473535447224703173241284797394575873934256211597642474850560,1743952133342156966786196425434148998208520083765606955136893506454631061181839117787578954606977619462400,5958127339323499685158878927970747689498879310032813292208325473923896625478998809580816112648492486912,10428932171398836028716041021608382166601806760544757712651077121835167901791717491269769084754402545920,13038925290571794760120215773705276424718100257479599504664612038606148278441148829114511215240128565504,3167229052157834141287318787169061428968401771231951476269807343340433846899843764586997966516318179584,3167162025035654493676721191175063794912261957353746767423327699142498576646234098617233478721590595840,3167162025035654493676721191175063794912261910670090911992394438156324191137035620637426440841846132992],
#[630171611389945703682026805832735321068599564871655721610646803017137388012318755627385578004406963975717716224,4894411507007181723461567504748293539445468876952068854528245497366294110179340154236718091537391474443878656,93148230942557737702493440370618351860099523535893570972498382573776399080131000625253334159439825898701056,56658335605040022334059980325966321405751582320648667183752319244384577322505429953314379872590699685085440,298782977599602569571823522727133440335439250424441567664546892534461576848698242053097259854524663070976,298730896870619620023862196652528432539134365003757124137315765250705465056294214001768416796843917574400,1011546882729013132705085382510045845346307943030451443872216987303687818838297486095052525710298829947136,1011560421966526089500813999799329187058813539490843072434485592888949812747578380720837990345432355963136,1708393805652191757979722624350772736088317400480694192323201935605127201928979548502920171434698513711360,363193176162647988039769585688497057344995687749930103216641420973553867084331582840269591090648088707328],
#[185779773900215754730950261199783166702153887824419877078988694083061494486268374186186452319982942259605521243392,551913891165111075022328569002204964030833899135275191870294214705442756951122639194422278073828761210550686976,11340175912283352950827853886230955329780518685742198473699265435549894432364933007290230640076561450600304896,11340175912283352950827853886230955329782420701039890171900456749604448939962437109869430601012169518491177216,232832671373324455429928675819626615659435969687277524949511936776431788345090276685676983921814572234311936,106800841405422254974642384590811384336386112316902167464978384892637818611309798107259812237699568961718528,198172969248012639119910550767120706272277931644808929400659386445755157066110967794123826525978412318329088,134032843978007731118294227733841553816760041661948466553272145372324638016198638678198853025766481708321024,5817514095456200363638241860872638097411388880611888520466608447306348854405433643339049666545894568888576,14056971295889349761482907640407099009994853385631824800667001994940335972340664493528209561405696246417664],
#[15151090089138060468165714560299425049528246260892882994537514742634331178304911427750617162963178539569002468409600,515579883431026322821459324628528371191978579840160443625392762048109938166105011194777615260205826934612931707136,2270564885800461720411380475663236368005642393019013223826075586277234403380357348589284822786971512542559011072,2270564894212114604812923125406958028410116507953676492818874916794190738209530045085456139603648997495232069888,29877563047462128152551936331979603234115813335722919185073627487270375069700174522924761150390816478462345472,6060008867564528005745817480629390256491557856756485233326837365894573310946693123006482478138410288534651136,29807205134824731353428769831571204687778883754154558364233904158590524652691384490432049677575787377621074176,6060008867564528005745817480629390256491557856764071432358663323174033983599023566443034924687832744958755072,29807205134357618869803153929379053645922529267027656602042249990182646901139521978176723482026280082887540992,6059579920405531673483932572985851107689807392175347665611504209060735064622661412894519921668839762277302528],
#[3989753301283700881245294840674060776404751271392816324539597843413337344015996880165513253776133562379634575600198400,4062430435094115622660167990122577096824850071487942904989072322126486182502146287204096476562735920637522187984128,508874029940351392894914417670464414953164347869254917423524220308929491760027126819700314622078366319105110381824,90214061772202800786838215764031029877078641063924426821281398431894891964957387044406815639783176836797438301440,1451404201934508726617863668810010276383701035383656562268228033407392214315397798846594940802684919356726776064,1451542528569579486476768487154306998780234429960027773006829478776426037490334856295626657625807779106241450240,1451542516772370898011187385140089616197624704298346723481850942097733877868787140134707205041020211201839534336,1451542516772370898011187385140089616197624704298346723481850942097733877868787140134707205041020211201839534336,1451542516772370898011187385140140721359234849754848607346515538233160080403044292059480482307278304273141928192,1451542516772370898011187385140374330756244350218710562113638995304855840950976457820071708669830734426067505408]]

def decode : ℕ → ℕ → List (ℕ × Bool)
  | 0,_ => []
  | len+1,v => ((v%128)/2,decide (v%2=1)) :: decode len (v/128)

def choice (i : ℕ) : List ℕ := choices[i]?.getD []
def path (n i : ℕ) : List (ℕ × Bool) :=
  decode (n-(choice i).length) ((packed[n]?.getD #[])[i]?.getD 0)

def mask : List ℕ → ℕ
  | [] => 0
  | x::xs => (2^x) ||| mask xs

lemma bit_mask (xs : List ℕ) (i : ℕ) : (mask xs).testBit i = true ↔ i∈xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := x) (b := i)]

def MaskSchedule (n : ℕ) (pm : List ℕ) (s : List (ℕ × Bool)) : Prop :=
  s.length=n-pm.length ∧ mask (s.map Prod.fst) = 2^(n-pm.length)-1 ∧
    s.IsChain (fun x y => (last n pm x + first n pm y).Prime)

instance (n : ℕ) (pm : List ℕ) (s : List (ℕ × Bool)) : Decidable (MaskSchedule n pm s) := by
  unfold MaskSchedule; infer_instance

lemma mask_sound {n : ℕ} {pm : List ℕ} {s : List (ℕ × Bool)} (h : MaskSchedule n pm s) :
    Schedule n pm s := by
  obtain ⟨len,m,ch⟩ := h
  refine ⟨?_,ch⟩
  apply List.Perm.symm
  apply List.Subperm.perm_of_length_le
  · apply List.subperm_of_subset List.nodup_range
    intro x hx
    apply (bit_mask _ _).mp
    rw [m,Nat.testBit_two_pow_sub_one]
    simpa using List.mem_range.mp hx
  · simp [len]

set_option maxRecDepth 4096 in
def checkedRow0 : ∀ j : Fin 10, 2*(choice j.val).length≤0 →
    MaskSchedule 0 (choice j.val) (path 0 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow1 : ∀ j : Fin 10, 2*(choice j.val).length≤1 →
    MaskSchedule 1 (choice j.val) (path 1 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow2 : ∀ j : Fin 10, 2*(choice j.val).length≤2 →
    MaskSchedule 2 (choice j.val) (path 2 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow3 : ∀ j : Fin 10, 2*(choice j.val).length≤3 →
    MaskSchedule 3 (choice j.val) (path 3 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow4 : ∀ j : Fin 10, 2*(choice j.val).length≤4 →
    MaskSchedule 4 (choice j.val) (path 4 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow5 : ∀ j : Fin 10, 2*(choice j.val).length≤5 →
    MaskSchedule 5 (choice j.val) (path 5 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow6 : ∀ j : Fin 10, 2*(choice j.val).length≤6 →
    MaskSchedule 6 (choice j.val) (path 6 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow7 : ∀ j : Fin 10, 2*(choice j.val).length≤7 →
    MaskSchedule 7 (choice j.val) (path 7 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow8 : ∀ j : Fin 10, 2*(choice j.val).length≤8 →
    MaskSchedule 8 (choice j.val) (path 8 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow9 : ∀ j : Fin 10, 2*(choice j.val).length≤9 →
    MaskSchedule 9 (choice j.val) (path 9 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow10 : ∀ j : Fin 10, 2*(choice j.val).length≤10 →
    MaskSchedule 10 (choice j.val) (path 10 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow11 : ∀ j : Fin 10, 2*(choice j.val).length≤11 →
    MaskSchedule 11 (choice j.val) (path 11 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow12 : ∀ j : Fin 10, 2*(choice j.val).length≤12 →
    MaskSchedule 12 (choice j.val) (path 12 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow13 : ∀ j : Fin 10, 2*(choice j.val).length≤13 →
    MaskSchedule 13 (choice j.val) (path 13 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow14 : ∀ j : Fin 10, 2*(choice j.val).length≤14 →
    MaskSchedule 14 (choice j.val) (path 14 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow15 : ∀ j : Fin 10, 2*(choice j.val).length≤15 →
    MaskSchedule 15 (choice j.val) (path 15 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow16 : ∀ j : Fin 10, 2*(choice j.val).length≤16 →
    MaskSchedule 16 (choice j.val) (path 16 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow17 : ∀ j : Fin 10, 2*(choice j.val).length≤17 →
    MaskSchedule 17 (choice j.val) (path 17 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow18 : ∀ j : Fin 10, 2*(choice j.val).length≤18 →
    MaskSchedule 18 (choice j.val) (path 18 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow19 : ∀ j : Fin 10, 2*(choice j.val).length≤19 →
    MaskSchedule 19 (choice j.val) (path 19 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow20 : ∀ j : Fin 10, 2*(choice j.val).length≤20 →
    MaskSchedule 20 (choice j.val) (path 20 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow21 : ∀ j : Fin 10, 2*(choice j.val).length≤21 →
    MaskSchedule 21 (choice j.val) (path 21 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow22 : ∀ j : Fin 10, 2*(choice j.val).length≤22 →
    MaskSchedule 22 (choice j.val) (path 22 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow23 : ∀ j : Fin 10, 2*(choice j.val).length≤23 →
    MaskSchedule 23 (choice j.val) (path 23 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow24 : ∀ j : Fin 10, 2*(choice j.val).length≤24 →
    MaskSchedule 24 (choice j.val) (path 24 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow25 : ∀ j : Fin 10, 2*(choice j.val).length≤25 →
    MaskSchedule 25 (choice j.val) (path 25 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow26 : ∀ j : Fin 10, 2*(choice j.val).length≤26 →
    MaskSchedule 26 (choice j.val) (path 26 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow27 : ∀ j : Fin 10, 2*(choice j.val).length≤27 →
    MaskSchedule 27 (choice j.val) (path 27 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow28 : ∀ j : Fin 10, 2*(choice j.val).length≤28 →
    MaskSchedule 28 (choice j.val) (path 28 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow29 : ∀ j : Fin 10, 2*(choice j.val).length≤29 →
    MaskSchedule 29 (choice j.val) (path 29 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow30 : ∀ j : Fin 10, 2*(choice j.val).length≤30 →
    MaskSchedule 30 (choice j.val) (path 30 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow31 : ∀ j : Fin 10, 2*(choice j.val).length≤31 →
    MaskSchedule 31 (choice j.val) (path 31 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow32 : ∀ j : Fin 10, 2*(choice j.val).length≤32 →
    MaskSchedule 32 (choice j.val) (path 32 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow33 : ∀ j : Fin 10, 2*(choice j.val).length≤33 →
    MaskSchedule 33 (choice j.val) (path 33 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow34 : ∀ j : Fin 10, 2*(choice j.val).length≤34 →
    MaskSchedule 34 (choice j.val) (path 34 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow35 : ∀ j : Fin 10, 2*(choice j.val).length≤35 →
    MaskSchedule 35 (choice j.val) (path 35 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow36 : ∀ j : Fin 10, 2*(choice j.val).length≤36 →
    MaskSchedule 36 (choice j.val) (path 36 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow37 : ∀ j : Fin 10, 2*(choice j.val).length≤37 →
    MaskSchedule 37 (choice j.val) (path 37 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow38 : ∀ j : Fin 10, 2*(choice j.val).length≤38 →
    MaskSchedule 38 (choice j.val) (path 38 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow39 : ∀ j : Fin 10, 2*(choice j.val).length≤39 →
    MaskSchedule 39 (choice j.val) (path 39 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow40 : ∀ j : Fin 10, 2*(choice j.val).length≤40 →
    MaskSchedule 40 (choice j.val) (path 40 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow41 : ∀ j : Fin 10, 2*(choice j.val).length≤41 →
    MaskSchedule 41 (choice j.val) (path 41 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow42 : ∀ j : Fin 10, 2*(choice j.val).length≤42 →
    MaskSchedule 42 (choice j.val) (path 42 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow43 : ∀ j : Fin 10, 2*(choice j.val).length≤43 →
    MaskSchedule 43 (choice j.val) (path 43 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow44 : ∀ j : Fin 10, 2*(choice j.val).length≤44 →
    MaskSchedule 44 (choice j.val) (path 44 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow45 : ∀ j : Fin 10, 2*(choice j.val).length≤45 →
    MaskSchedule 45 (choice j.val) (path 45 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow46 : ∀ j : Fin 10, 2*(choice j.val).length≤46 →
    MaskSchedule 46 (choice j.val) (path 46 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow47 : ∀ j : Fin 10, 2*(choice j.val).length≤47 →
    MaskSchedule 47 (choice j.val) (path 47 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow48 : ∀ j : Fin 10, 2*(choice j.val).length≤48 →
    MaskSchedule 48 (choice j.val) (path 48 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow49 : ∀ j : Fin 10, 2*(choice j.val).length≤49 →
    MaskSchedule 49 (choice j.val) (path 49 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow50 : ∀ j : Fin 10, 2*(choice j.val).length≤50 →
    MaskSchedule 50 (choice j.val) (path 50 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow51 : ∀ j : Fin 10, 2*(choice j.val).length≤51 →
    MaskSchedule 51 (choice j.val) (path 51 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow52 : ∀ j : Fin 10, 2*(choice j.val).length≤52 →
    MaskSchedule 52 (choice j.val) (path 52 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow53 : ∀ j : Fin 10, 2*(choice j.val).length≤53 →
    MaskSchedule 53 (choice j.val) (path 53 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow54 : ∀ j : Fin 10, 2*(choice j.val).length≤54 →
    MaskSchedule 54 (choice j.val) (path 54 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow55 : ∀ j : Fin 10, 2*(choice j.val).length≤55 →
    MaskSchedule 55 (choice j.val) (path 55 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
def checkedRow56 : ∀ j : Fin 10, 2*(choice j.val).length≤56 →
    MaskSchedule 56 (choice j.val) (path 56 j.val) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checked : ∀ n : Fin 57, ∀ j : Fin 10, 2*(choice j.val).length≤n.val →
    Schedule n.val (choice j.val) (path n.val j.val) := by
  intro n j h
  apply mask_sound
  fin_cases n
  · exact checkedRow0 j h
  · exact checkedRow1 j h
  · exact checkedRow2 j h
  · exact checkedRow3 j h
  · exact checkedRow4 j h
  · exact checkedRow5 j h
  · exact checkedRow6 j h
  · exact checkedRow7 j h
  · exact checkedRow8 j h
  · exact checkedRow9 j h
  · exact checkedRow10 j h
  · exact checkedRow11 j h
  · exact checkedRow12 j h
  · exact checkedRow13 j h
  · exact checkedRow14 j h
  · exact checkedRow15 j h
  · exact checkedRow16 j h
  · exact checkedRow17 j h
  · exact checkedRow18 j h
  · exact checkedRow19 j h
  · exact checkedRow20 j h
  · exact checkedRow21 j h
  · exact checkedRow22 j h
  · exact checkedRow23 j h
  · exact checkedRow24 j h
  · exact checkedRow25 j h
  · exact checkedRow26 j h
  · exact checkedRow27 j h
  · exact checkedRow28 j h
  · exact checkedRow29 j h
  · exact checkedRow30 j h
  · exact checkedRow31 j h
  · exact checkedRow32 j h
  · exact checkedRow33 j h
  · exact checkedRow34 j h
  · exact checkedRow35 j h
  · exact checkedRow36 j h
  · exact checkedRow37 j h
  · exact checkedRow38 j h
  · exact checkedRow39 j h
  · exact checkedRow40 j h
  · exact checkedRow41 j h
  · exact checkedRow42 j h
  · exact checkedRow43 j h
  · exact checkedRow44 j h
  · exact checkedRow45 j h
  · exact checkedRow46 j h
  · exact checkedRow47 j h
  · exact checkedRow48 j h
  · exact checkedRow49 j h
  · exact checkedRow50 j h
  · exact checkedRow51 j h
  · exact checkedRow52 j h
  · exact checkedRow53 j h
  · exact checkedRow54 j h
  · exact checkedRow55 j h
  · exact checkedRow56 j h

theorem permutation_upto_three {n k : ℕ} (hn : n≤56) (hk : k≤3) (h : 2*k≤n)
    (pm : Equiv.Perm (Fin k)) : ∃ p, Schedule n (List.ofFn (fun i => (pm i).val)) p := by
  have hp := pm.ofFn_comp_perm (fun i => i.val)
  have mh : List.ofFn (fun i => (pm i).val) ∈ (List.range k).permutations' := by
    apply List.mem_permutations'.mpr
    have en : List.ofFn (fun i : Fin k => i.val) = List.range k := by interval_cases k <;> rfl
    change (List.ofFn (fun i => (pm i).val)).Perm (List.ofFn (fun i : Fin k => i.val)) at hp
    rw [en] at hp
    exact hp
  have sub : ∀ m∈(List.range k).permutations', ∃ i : Fin 10, choice i.val = m := by
    interval_cases k <;> decide
  obtain ⟨i,hi⟩ := sub _ mh
  refine ⟨path n i.val,?_⟩
  rw [←hi]
  exact checked ⟨n,by omega⟩ i (by simpa [hi])

theorem permutation_tiny {n k : ℕ} (hn : n≤56) (hk : k=2 ∨ k=3) (h : 2*k≤n)
    (pm : Equiv.Perm (Fin k)) : ∃ p, Schedule n (List.ofFn (fun i => (pm i).val)) p :=
  permutation_upto_three hn (by omega) h pm

end Erdos473MatchingSchedule

end

section

/- Substitute actual prime-sum boundary words into a finite compressed schedule. -/

namespace Erdos473CleanShell

open Erdos473MatchingSchedule

namespace Boundary

variable {N n k : ℕ} (B : Boundary N n k)

def matchingList := List.ofFn fun i : Fin k => (B.pairing i).val

def baseWord (i : ℕ) : List ℕ :=
  if i < n-2*k then [i+1] else if h : i-(n-2*k) < k then B.word ⟨i-(n-2*k),h⟩ else []

def oriented (a : ℕ × Bool) := if a.2 then (B.baseWord a.1).reverse else B.baseWord a.1

lemma baseEnds (hk : 2*k ≤ n) {i : ℕ} (hi : i < n-k) :
    (B.baseWord i).head?=some (ends n B.matchingList i).1 ∧
    (B.baseWord i).getLast?=some (ends n B.matchingList i).2 := by
  by_cases h : i < n-2*k
  · simp [baseWord,matchingList,ends,h]
  · have h' : i-(n-2*k) < k := by omega
    have h1 := B.head ⟨i-(n-2*k),h'⟩
    have h2 := B.tail ⟨i-(n-2*k),h'⟩
    simpa [baseWord,matchingList,ends,h,h',List.getElem?_eq_getElem] using And.intro h1 h2

lemma oriented_ends (hk : 2*k ≤ n) (a : ℕ × Bool) (ha : a.1 < n-k) :
    (B.oriented a).head?=some (first n B.matchingList a) ∧
    (B.oriented a).getLast?=some (last n B.matchingList a) := by
  cases a with
  | mk i b =>
    have e := B.baseEnds hk ha
    cases b <;> simp_all [oriented,first,last]

lemma base_unique (hk : 2*k ≤ n) {i j x : ℕ} (hi : i < n-k) (hj : j < n-k)
    (hx : x∈B.baseWord i) (hy : x∈B.baseWord j) : i=j := by
  by_cases a : i < n-2*k <;> by_cases b : j < n-2*k
  · simp [baseWord,a] at hx; simp [baseWord,b] at hy; omega
  · have hj' : j-(n-2*k) < k := by omega
    simp [baseWord,a] at hx; simp [baseWord,b,hj'] at hy
    have := (B.covers x).mp ⟨_,hy⟩
    omega
  · have hi' : i-(n-2*k) < k := by omega
    simp [baseWord,a,hi'] at hx; simp [baseWord,b] at hy
    have := (B.covers x).mp ⟨_,hx⟩
    omega
  · have hi' : i-(n-2*k) < k := by omega
    have hj' : j-(n-2*k) < k := by omega
    simp [baseWord,a,hi'] at hx; simp [baseWord,b,hj'] at hy
    by_contra ne
    exact B.disjoint _ _ (fun eq => by have z := congrArg Fin.val eq; simp at z; omega) hx hy

lemma oriented_mem (a : ℕ × Bool) (x : ℕ) : x∈B.oriented a ↔ x∈B.baseWord a.1 := by
  unfold oriented; split <;> simp

lemma base_props (hk : 2*k ≤ n) (i : ℕ) (hi : i < n-k) :
    (B.baseWord i).Nodup ∧ (B.baseWord i).IsChain (fun x y => (x+y).Prime) := by
  by_cases a : i < n-2*k
  · simp [baseWord,a]
  · have h : i-(n-2*k) < k := by omega
    simpa only [baseWord,if_neg a,dif_pos h] using And.intro (B.simple ⟨_,h⟩) (B.edges ⟨_,h⟩)

theorem realize (hN : n ≤ N) (hk : 2*k ≤ n) (l : List (ℕ × Bool))
    (cert : Schedule n B.matchingList l) : Erdos473CoinPaths.ListPath N := by
  have pm : (l.map Prod.fst).Perm (List.range (n-k)) := by simpa [matchingList] using cert.1
  have valid {a : ℕ × Bool} (ha : a∈l) : a.1 < n-k :=
    List.mem_range.mp (pm.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have covers (i : ℕ) (hi : i < n-k) : ∃ a∈l, a.1=i :=
    List.mem_map.mp (pm.mem_iff.mpr (List.mem_range.mpr hi))
  refine ⟨l.flatMap B.oriented,List.nodup_flatMap.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    have e := (B.base_props hk _ (valid ha)).1
    unfold oriented
    split <;> simpa using e
  · have p := (List.pairwise_map.mp (show (l.map Prod.fst).Nodup from pm.symm.nodup List.nodup_range))
    apply p.imp_of_mem
    intro a b ha hb diff x xh yh
    exact diff (B.base_unique hk (valid ha) (valid hb) ((B.oriented_mem _ _).mp xh) ((B.oriented_mem _ _).mp yh))
  · intro x
    constructor
    · intro h
      obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp h
      have h := (B.oriented_mem _ _).mp hx
      have v := valid ha
      by_cases sm : a.1 < n-2*k
      · simp [baseWord,sm] at h; omega
      · have e : a.1-(n-2*k) < k := by omega
        simp [baseWord,sm,e] at h
        have := (B.covers x).mp ⟨_,h⟩
        omega
    · intro hx
      by_cases sm : x ≤ n-2*k
      · obtain ⟨a,ha,e⟩ := covers (x-1) (by omega)
        refine List.mem_flatMap.mpr ⟨a,ha,(B.oriented_mem _ _).mpr ?_⟩
        simp [e,baseWord,show x-1 < n-2*k by omega,show x-1+1=x by omega]
      · obtain ⟨i,hi⟩ := (B.covers x).mpr ⟨by omega,hx.2⟩
        obtain ⟨a,ha,e⟩ := covers (n-2*k+i.val) (by have := i.isLt; omega)
        refine List.mem_flatMap.mpr ⟨a,ha,(B.oriented_mem _ _).mpr ?_⟩
        simpa [e,baseWord,show ¬n-2*k+i.val < n-2*k by omega] using hi
  · change ((l.map B.oriented).flatten).IsChain _
    apply (List.isChain_flatten (by
      intro he
      obtain ⟨a,ha,e⟩ := List.mem_map.mp he
      have h := (B.oriented_ends hk a (valid ha)).1
      simp [e] at h)).mpr
    constructor
    · intro w hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      have e := (B.base_props hk _ (valid ha)).2
      unfold oriented
      split
      · rw [List.isChain_reverse]; simpa only [Nat.add_comm] using e
      · exact e
    · rw [List.isChain_map]
      rw [List.isChain_iff_getElem]
      intro i hi
      have e := (List.isChain_iff_getElem.mp cert.2) i hi
      exact link_of (B.oriented_ends hk _ (valid (List.getElem_mem _))).2
        (B.oriented_ends hk _ (valid (List.getElem_mem _))).1 e

theorem finite_of_schedule (hN : n≤N) (hk : 2*k≤n) (l : List (ℕ × Bool))
    (cert : Schedule n B.matchingList l) : Erdos473CoinPaths.PathAt N := by
  obtain ⟨w,wd,wm,we⟩ := B.realize hN hk l cert
  exact Erdos473Twin.perm_of_list N w wd wm we

include B in
theorem tiny_path (hN : n≤N) (hn : n≤56) (hk : 2*k≤n) (ks : k=2 ∨ k=3) :
    Erdos473CoinPaths.PathAt N := by
  obtain ⟨l,h⟩ := Erdos473MatchingSchedule.permutation_tiny hn ks hk B.pairing
  exact B.finite_of_schedule hN hk l h

theorem zero_order {N n : ℕ} (B : Boundary N n 0) (hN : n≤N) : N=n := by
  by_contra ne
  obtain ⟨i,_⟩ := (B.covers N).mpr (by omega)
  exact Fin.elim0 i

end Boundary
end Erdos473CleanShell

end

section

/- Arithmetic step interface for the prescribed-matching induction. -/

namespace Erdos473MatchingInduction

def SizeBound (C : ℝ) (n k : ℕ) : Prop :=
  (k:ℝ) ≤ C*(Real.log (2*(n:ℝ)))^3

def Next (C : ℝ) (n m j : ℕ) : Prop :=
  m<n ∧ 2≤ m ∧ SizeBound C m j ∧ 10000*j≤ m

inductive BigStep (C : ℝ) (n k : ℕ) : Prop
  | grow (u t d : ℕ) (size : n=u+2*t) (hd : 0<d) (room : 2*k+d≤t)
      (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime)
      (next : Next C n (u+2*k+2*d) (k+d))
  | shrink (u t d e : ℕ) (size : n=u+2*t) (hd : 0<d) (room : 2*k+d≤t)
      (space : 2*d+e≤k) (de : d≤e)
      (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime) (r : (n+u+1+2*d+2*e).Prime)
      (next : Next C n (u+2*k) (k-d))

end Erdos473MatchingInduction

end

section

/- Independently switching each marked top preimage while using only three prime sums. -/

namespace Erdos473IndependentTile

open Erdos473RepairPermutation

def swapNat (k d e : ℕ) (bits : ℕ → Bool) (i : ℕ) : ℕ :=
  if k-d ≤ i then if bits (i-(k-d)) then i-(d+e) else i
  else if k-2*d-e ≤ i ∧ i < k-d-e then if bits (i-(k-2*d-e)) then i+d+e else i
  else i

lemma swap_high {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool) {r : ℕ} (hr : r < d) :
    swapNat k d e bits (k-d+r) = if bits r then k-2*d-e+r else k-d+r := by
  unfold swapNat
  rw [if_pos (by omega),show k-d+r-(k-d)=r by omega]
  split <;> omega

lemma swap_low {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool) {r : ℕ} (hr : r < d) :
    swapNat k d e bits (k-2*d-e+r) = if bits r then k-d+r else k-2*d-e+r := by
  unfold swapNat
  rw [if_neg (by omega),if_pos (by constructor <;> omega),show k-2*d-e+r-(k-2*d-e)=r by omega]
  split <;> omega

lemma swap_mid {k d e i : ℕ} (bits : ℕ → Bool) (h₁ : i < k-d)
    (h₂ : i < k-2*d-e ∨ k-d-e ≤ i) : swapNat k d e bits i=i := by
  unfold swapNat
  rw [if_neg (by omega),if_neg (by omega)]

lemma swap_invol {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool)
    {i : ℕ} (hi : i < k) : swapNat k d e bits (swapNat k d e bits i)=i := by
  by_cases a : k-d ≤ i
  · let r := i-(k-d)
    have hr : r < d := by dsimp [r]; omega
    have eq : i=k-d+r := by dsimp [r]; omega
    rw [eq,swap_high room de bits hr]
    cases h : bits r <;> simp [h,swap_high room de bits hr,swap_low room de bits hr]
  by_cases b : k-2*d-e ≤ i ∧ i < k-d-e
  · let r := i-(k-2*d-e)
    have hr : r < d := by dsimp [r]; omega
    have eq : i=k-2*d-e+r := by dsimp [r]; omega
    rw [eq,swap_low room de bits hr]
    cases h : bits r <;> simp [h,swap_high room de bits hr,swap_low room de bits hr]
  rw [swap_mid bits (by omega : i < k-d) (by omega),swap_mid bits (by omega : i < k-d) (by omega)]

def swapFin {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool) (i : Fin k) : Fin k :=
  ⟨swapNat k d e bits i.val, by unfold swapNat; split_ifs <;> omega⟩

def swapEquiv {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool) : Equiv.Perm (Fin k) where
  toFun := swapFin room de bits
  invFun := swapFin room de bits
  left_inv i := Fin.ext (swap_invol room de bits i.isLt)
  right_inv i := Fin.ext (swap_invol room de bits i.isLt)

def perm {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool) : Equiv.Perm (Fin k) :=
  (swapEquiv room de bits).trans ((tile k d e (by omega)).trans (swapEquiv room de bits))

lemma preimage {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool) (r : Fin d) :
    ((perm room de bits).symm (high (by omega) r)).val =
      if bits r.val then k-d+r.val else k-d-e+r.val := by
  change swapNat k d e bits
    (if swapNat k d e bits (k-d+r.val) < k-d-e then swapNat k d e bits (k-d+r.val)
     else if swapNat k d e bits (k-d+r.val) < k-d then swapNat k d e bits (k-d+r.val)+d
     else swapNat k d e bits (k-d+r.val)-e) = _
  rw [swap_high room de bits r.isLt]
  cases h : bits r.val
  · simp only [Bool.false_eq_true,if_false]
    rw [if_neg (by omega),if_neg (by omega),swap_mid bits (by omega) (by omega)]
    omega
  · simp only [if_true]
    rw [if_pos (by omega),swap_low room de bits r.isLt,h]
    rfl

lemma displacement {k d e : ℕ} (room : 2*d+e ≤ k) (de : d ≤ e) (bits : ℕ → Bool) (i : Fin k) :
    let j := ((perm room de bits) i).val
    j=i.val ∨ j=i.val+e ∨ j+d=i.val := by
  let x := i.val
  let T := fun i : ℕ => if i < k-d-e then i else if i < k-e then i+e else i-d
  change swapNat k d e bits (T (swapNat k d e bits x))=x ∨
    swapNat k d e bits (T (swapNat k d e bits x))=x+e ∨ swapNat k d e bits (T (swapNat k d e bits x))+d=x
  have hx : x < k := i.isLt
  by_cases a : k-d ≤ x
  · let r := x-(k-d)
    have hr : r < d := by dsimp [r]; omega
    have eq : x=k-d+r := by dsimp [r]; omega
    rw [eq,swap_high room de bits hr]
    have lo : T (k-2*d-e+r)=k-2*d-e+r := by dsimp [T]; split_ifs <;> omega
    have hi : T (k-d+r)=k-d+r-d := by dsimp [T]; split_ifs <;> omega
    cases h : bits r <;> simp only [Bool.false_eq_true,if_false,if_true,lo,hi]
    · rw [swap_mid bits (by omega) (by omega)]; omega
    · rw [swap_low room de bits hr,h]; simp
  by_cases b : k-2*d-e ≤ x ∧ x < k-d-e
  · let r := x-(k-2*d-e)
    have hr : r < d := by dsimp [r]; omega
    have eq : x=k-2*d-e+r := by dsimp [r]; omega
    rw [eq,swap_low room de bits hr]
    have lo : T (k-2*d-e+r)=k-2*d-e+r := by dsimp [T]; split_ifs <;> omega
    have hi : T (k-d+r)=k-d+r-d := by dsimp [T]; split_ifs <;> omega
    cases h : bits r <;> simp only [Bool.false_eq_true,if_false,if_true,lo,hi]
    · rw [swap_low room de bits hr,h]; simp
    · rw [swap_mid bits (by omega) (by omega)]; omega
  rw [swap_mid bits (by omega : x < k-d) (by omega)]
  by_cases l : x < k-d-e
  · rw [show T x=x by simp [T,l],swap_mid bits (by omega) (by omega)]
    exact Or.inl rfl
  by_cases m : x < k-e
  · rw [show T x=x+e by simp [T,l,m]]
    let r := x+e-(k-d)
    have hr : r < d := by dsimp [r]; omega
    have eq : x+e=k-d+r := by dsimp [r]; omega
    rw [eq,swap_high room de bits hr]
    split <;> omega
  · rw [show T x=x-d by simp [T,l,m],swap_mid bits (by omega) (by omega)]
    omega

theorem prime_edge {n u k d e : ℕ} (hn : 2*k ≤ n) (room : 2*d+e ≤ k) (de : d ≤ e)
    (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime) (r : (n+u+1+2*d+2*e).Prime)
    (bits : ℕ → Bool) (i : Fin k) :
    (n-2*i.val+(u+1+2*d+2*((perm room de bits) i).val)).Prime := by
  rcases displacement room de bits i with h | h | h
  · convert q using 1 <;> omega
  · convert r using 1 <;> omega
  · convert p using 1 <;> omega

end Erdos473IndependentTile

end

section

/- Two disjoint systems of pairs admit independent, noncolliding representatives. -/

namespace Erdos473RepairMasks

open Finset

lemma double_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (U : Finset α)
    (f g : ι ↪ α) (apart : ∀ i j, f i ≠ g j)
    (hf : ∀ i∈s, f i ∈ U) (hg : ∀ i∈s, g i ∈ U) : s.card+s.card ≤ U.card := by
  classical
  have d : Disjoint (s.map f) (s.map g) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hy
    exact apart i j eq.symm
  have sub : s.map f ∪ s.map g ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha|ha
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      exact hf i hi
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      exact hg i hi
  simpa [Finset.card_union_of_disjoint d] using Finset.card_le_card sub

theorem independent_masks {d k : ℕ} (L0 L1 R0 R1 : Fin d ↪ Fin k) (M : Fin k ≃ Fin k)
    (hL : ∀ i j, L0 i ≠ L1 j) (hR : ∀ i j, R0 i ≠ R1 j) :
    ∃ bl br : Fin d → Bool, ∀ i j, M (if bl i then L1 i else L0 i) ≠
      (if br j then R1 j else R0 j) := by
  classical
  let t : Fin d ⊕ Fin d → Finset (Fin k) :=
    Sum.elim (fun i => {M (L0 i), M (L1 i)}) (fun j => {R0 j,R1 j})
  have hall (s : Finset (Fin d ⊕ Fin d)) : s.card ≤ (s.biUnion t).card := by
    have left := double_le s.toLeft (s.biUnion t) (L0.trans M.toEmbedding) (L1.trans M.toEmbedding)
      (fun i j h => hL i j (M.injective h))
      (fun i hi => Finset.mem_biUnion.mpr ⟨Sum.inl i,Finset.mem_toLeft.mp hi,by simp [t]⟩)
      (fun i hi => Finset.mem_biUnion.mpr ⟨Sum.inl i,Finset.mem_toLeft.mp hi,by simp [t]⟩)
    have right := double_le s.toRight (s.biUnion t) R0 R1 hR
      (fun i hi => Finset.mem_biUnion.mpr ⟨Sum.inr i,Finset.mem_toRight.mp hi,by simp [t]⟩)
      (fun i hi => Finset.mem_biUnion.mpr ⟨Sum.inr i,Finset.mem_toRight.mp hi,by simp [t]⟩)
    have eq := Finset.card_toLeft_add_card_toRight (u := s)
    omega
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let bl := fun i => decide (f (Sum.inl i) = M (L1 i))
  let br := fun j => decide (f (Sum.inr j) = R1 j)
  have left (i) : M (if bl i then L1 i else L0 i) = f (Sum.inl i) := by
    have mem := hm (Sum.inl i)
    simp only [t,Sum.elim_inl,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with e|e
    · have ne : f (Sum.inl i) ≠ M (L1 i) := fun eq => hL i i (M.injective (e.symm.trans eq))
      simp [bl,ne,e.symm]
    · simp [bl,e]
  have right (j) : (if br j then R1 j else R0 j) = f (Sum.inr j) := by
    have mem := hm (Sum.inr j)
    simp only [t,Sum.elim_inr,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with e|e
    · have ne : f (Sum.inr j) ≠ R1 j := fun eq => hR j j (e.symm.trans eq)
      simp [br,ne,e.symm]
    · simp [br,e]
  refine ⟨bl,br,?_⟩
  intro i j eq
  have bad := hf ((left i).symm.trans (eq.trans (right j)))
  cases bad

end Erdos473RepairMasks

end

section

/- Every arbitrary prescribed matching contracts using a single suitable triple of primes. -/

namespace Erdos473CleanShell

open Erdos473IndependentTile Erdos473RepairPermutation

def nearEmb {k d e : ℕ} (room : 2*d+e≤k) : Fin d ↪ Fin k where
  toFun r := ⟨k-d-e+r.val,by omega⟩
  inj' r s eq := by apply Fin.ext; have h := congrArg Fin.val eq; dsimp at h; omega

def extendMask {d : ℕ} (b : Fin d → Bool) (i : ℕ) := if h : i<d then b ⟨i,h⟩ else false

lemma mask_pre {k d e : ℕ} (room : 2*d+e≤k) (de : d≤e) (b : Fin d → Bool) (i : Fin d) :
    (perm room de (extendMask b)).symm (high (by omega) i) =
      if b i then high (by omega) i else nearEmb room i := by
  apply Fin.ext
  rw [preimage]
  simp only [extendMask,dif_pos i.isLt,Fin.eta]
  cases b i <;> rfl

theorem triple_contract {N n u t k d e : ℕ} (old : Boundary N n k) (hN : n≤N)
    (size : n=u+2*t) (hd : 0<d) (room : 2*k+d≤t)
    (space : 2*d+e≤k) (de : d≤e)
    (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime) (r : (n+u+1+2*d+2*e).Prime) :
    Nonempty (Boundary N (u+2*k) (k-d)) := by
  have dk : d≤k := by omega
  have dis : ∀ i j : Fin d, nearEmb space i≠highEmb dk j := by
    intro i j he
    have z := congrArg Fin.val he
    change k-d-e+i.val=k-d+j.val at z
    omega
  obtain ⟨bl,br,sep⟩ := Erdos473RepairMasks.independent_masks (nearEmb space) (highEmb dk)
    (nearEmb space) (highEmb dk) old.pairing dis dis
  let π := perm space de (extendMask bl)
  let ρ := perm space de (extendMask br)
  apply contract_permuted old hN size hd dk room p q π ρ
  · exact prime_edge (by omega : 2*k≤n) space de p q r (extendMask bl)
  · intro j
    have h := prime_edge (by omega : 2*k≤n) space de p q r (extendMask br) j
    change (n-2*j.val+(u+1+2*d+2*(ρ j).val)).Prime at h
    change (n-(2*j.val+1)+(u+2+2*d+2*(ρ j).val)).Prime
    convert h using 1 <;> omega
  · intro i j
    change old.pairing ((perm space de (extendMask bl)).symm (high dk i))≠
      (perm space de (extendMask br)).symm (high dk j)
    rw [mask_pre,mask_pre]
    exact sep i j

end Erdos473CleanShell

end

section

/- The all-p expansion of an arbitrary prescribed boundary. -/

namespace Erdos473CleanShell

def emptyBoundary (n : ℕ) : Boundary n n 0 where
  pairing := Equiv.refl _
  word := Fin.elim0
  head i := Fin.elim0 i
  tail i := Fin.elim0 i
  simple i := Fin.elim0 i
  edges i := Fin.elim0 i
  disjoint i := Fin.elim0 i
  covers x := by simp

def descending {N s m : ℕ} (mu : Equiv.Perm (Fin m)) (row : Fin m → List ℕ)
    (hd : ∀ i, (row i).head?=some (s+2*i.val+1))
    (tl : ∀ i, (row i).getLast?=some (s+2*(mu i).val+2))
    (nd : ∀ i, (row i).Nodup) (ed : ∀ i, (row i).IsChain (fun x y => (x+y).Prime))
    (sep : ∀ i j, i≠j → (row i).Disjoint (row j))
    (cov : ∀ x, (∃ i, x∈row i) ↔ s < x ∧ x ≤ N) : Boundary N (s+2*m) m where
  pairing := (Fin.revPerm.trans mu.symm).trans Fin.revPerm
  word i := (row (mu.symm i.rev)).reverse
  head i := by
    rw [List.head?_reverse,tl,mu.apply_symm_apply]
    apply congrArg some
    change s+2*(m-(i.val+1))+2=_
    omega
  tail i := by
    rw [List.getLast?_reverse,hd]
    apply congrArg some
    change _=s+2*m-(2*(m-((mu.symm i.rev).val+1))+1)
    omega
  simple i := by simpa only [List.nodup_reverse] using nd (mu.symm i.rev)
  edges i := by rw [List.isChain_reverse]; simpa only [Nat.add_comm] using ed (mu.symm i.rev)
  disjoint i j ne x hi hj := sep _ _ (fun e => ne (Fin.rev_injective (mu.symm.injective e)))
    (List.mem_reverse.mp hi) (List.mem_reverse.mp hj)
  covers x := by
    simp only [Nat.add_sub_cancel,List.mem_reverse]
    rw [←cov]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨_,hi⟩
    · rintro ⟨i,hi⟩; exact ⟨(mu i).rev,by simpa using hi⟩

theorem expand {N n u t k d : ℕ} (old : Boundary N n k) (hN : n≤N)
    (size : n=u+2*t) (hd : 0<d) (room : 2*k+d≤t)
    (p : (n+u+1).Prime) (q : (n+u+1+2*d).Prime) :
    Nonempty (Boundary N (u+2*k+2*d) (k+d)) := by
  let len := t-2*k
  have eq : u+2*k+2*len=n-2*k := by dsimp [len]; omega
  have pe : 2*(u+2*k)+2*len+1=n+u+1 := by dsimp [len]; omega
  obtain ⟨G,hs,hu⟩ := Erdos473Shell.shell_decomposition (u+2*k) len d hd (by dsimp [len]; omega)
    (pe ▸ p) (by simpa only [pe] using q)
  let f (r : Fin d) : Fin d := ⟨(len-1-r.val)%d,Nat.mod_lt _ hd⟩
  have inj : Function.Injective f := by
    intro a b h
    have e := congrArg Fin.val h
    change (len-1-a.val)%d=(len-1-b.val)%d at e
    have ha := List.mem_of_getLast? (hs a).2.2.2.1
    have hb := List.mem_of_getLast? (hs b).2.2.2.1
    rw [e] at ha
    exact (hu _ ((hs b).2.2.2.2 _ hb)).unique ha hb
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let mu := (finSumFinEquiv.symm.trans (old.pairing.sumCongr σ)).trans finSumFinEquiv
  let LL (i : Fin k) := u+2*i.val+1
  let RR (j : Fin k) := u+2*j.val+2
  let H (i : Fin k) := LL i :: (old.word i ++ [RR (old.pairing i)])
  let F : Fin (k+d) → List ℕ := Fin.addCases H G
  have fl (i : Fin k) : F (Fin.castAdd d i)=H i := Fin.addCases_left _
  have fr (r : Fin d) : F (Fin.natAdd k r)=G r := Fin.addCases_right _
  have ml (i : Fin k) : mu (Fin.castAdd d i)=Fin.castAdd d (old.pairing i) := by simp [mu]
  have mr (r : Fin d) : mu (Fin.natAdd k r)=Fin.natAdd k (σ r) := by simp [mu]
  have lb (i : Fin k) : u<LL i ∧ LL i≤u+2*k := by dsimp [LL]; omega
  have rb (j : Fin k) : u<RR j ∧ RR j≤u+2*k := by dsimp [RR]; omega
  have ob (a : Fin k) {x : ℕ} (hx : x∈old.word a) := (old.covers x).mp ⟨a,hx⟩
  have gb (r : Fin d) {x : ℕ} (hx : x∈G r) : u+2*k<x ∧ x≤n-2*k := by
    simpa only [eq] using (hs r).2.2.2.2 x hx
  have memH (i : Fin k) (x : ℕ) : x∈H i ↔ x=LL i ∨ x∈old.word i ∨ x=RR (old.pairing i) := by simp [H]
  have disHG (i : Fin k) (r : Fin d) : (H i).Disjoint (G r) := by
    intro x hx gx
    have g := gb r gx
    rcases (memH i x).mp hx with a|a|a
    · have := lb i; omega
    · have := ob i a; omega
    · have := rb (old.pairing i); omega
  have LL_RR (i j : Fin k) : LL i≠RR j := by dsimp [LL,RR]; omega
  rw [show u+2*k+2*d=u+2*(k+d) by omega]
  refine ⟨descending mu F ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun r => ?_)
    · rw [fl]; rfl
    · rw [fr]; simpa [Nat.mul_add,Nat.add_assoc] using (hs r).2.2.1
  · refine Fin.addCases (fun i => ?_) (fun r => ?_)
    · rw [fl,ml]; simp [H,RR,List.getLast?_cons,List.getLast?_append]
    · rw [fr,mr]; convert (hs r).2.2.2.1 using 2; dsimp [σ,f]; omega
  · refine Fin.addCases (fun i => ?_) (fun r => ?_)
    · rw [fl,List.nodup_cons,List.nodup_append]
      have a : LL i ∉ old.word i := by intro e; have := ob i e; have := lb i; omega
      have b : RR (old.pairing i) ∉ old.word i := by intro e; have := ob i e; have := rb (old.pairing i); omega
      simp [a,LL_RR,old.simple]
      rintro _ h rfl
      exact b h
    · rw [fr]; exact (hs r).1
  · refine Fin.addCases (fun i => ?_) (fun r => ?_)
    · rw [fl]
      change (([LL i]++old.word i)++[RR (old.pairing i)]).IsChain _
      apply List.IsChain.append_overlap _ _ (by intro ne; have a := old.head i; simp [ne] at a)
      · exact List.isChain_append.mpr ⟨by simp,old.edges i,link_of (a:=LL i) rfl (old.head i)
          (by convert p using 1 <;> dsimp [LL] <;> omega)⟩
      · exact List.isChain_append.mpr ⟨old.edges i,by simp,link_of (b:=RR (old.pairing i)) (old.tail i) rfl
          (by convert p using 1 <;> dsimp [RR] <;> have := (old.pairing i).isLt <;> omega)⟩
    · rw [fr]; exact (hs r).2.1
  · refine Fin.addCases (fun i => ?_) (fun r => ?_)
    · refine Fin.addCases (fun j => ?_) (fun s => ?_)
      · rw [fl,fl]; intro ne x h g
        have ij : i≠j := fun e => ne (congrArg (Fin.castAdd d) e)
        rcases (memH i x).mp h with a|a|a <;> rcases (memH j x).mp g with b|b|b
        · apply ij; apply Fin.ext; dsimp [LL] at a b; omega
        · have := lb i; have := ob j b; omega
        · exact LL_RR i (old.pairing j) (a.symm.trans b)
        · have := ob i a; have := lb j; omega
        · exact old.disjoint i j ij a b
        · have := ob i a; have := rb (old.pairing j); omega
        · exact LL_RR j (old.pairing i) (b.symm.trans a)
        · have := rb (old.pairing i); have := ob j b; omega
        · apply ij; apply old.pairing.injective; apply Fin.ext; dsimp [RR] at a b; omega
      · rw [fl,fr]; exact fun _ => disHG i s
    · refine Fin.addCases (fun j => ?_) (fun s => ?_)
      · rw [fr,fl]; exact fun _ => (disHG j r).symm
      · rw [fr,fr]; intro ne x h g
        exact ne (congrArg (Fin.natAdd k) ((hu _ ((hs r).2.2.2.2 x h)).unique h g))
  · intro x
    constructor
    · rintro ⟨i,hi⟩
      refine Fin.addCases (fun j hj => ?_) (fun r hr => ?_) i hi
      · rcases (memH j x).mp (fl j ▸ hj) with a|a|a
        · have := lb j; omega
        · have := ob j a; omega
        · have := rb (old.pairing j); omega
      · have := gb r (fr r ▸ hr); omega
    · intro hx
      by_cases small : x≤u+2*k
      · let i : Fin k := ⟨(x-u-1)/2,by omega⟩
        by_cases odd : (x-u-1)%2=0
        · refine ⟨Fin.castAdd d i,(fl i).symm ▸ (memH i x).mpr (Or.inl ?_)⟩
          dsimp [LL,i]; omega
        · let j := old.pairing.symm i
          refine ⟨Fin.castAdd d j,(fl j).symm ▸ (memH j x).mpr (Or.inr (Or.inr ?_))⟩
          dsimp [RR,j]; rw [old.pairing.apply_symm_apply]; dsimp [i]; omega
      by_cases middle : x≤n-2*k
      · obtain ⟨r,hr,_⟩ := hu x (by rw [eq]; omega)
        exact ⟨Fin.natAdd k r,(fr r).symm ▸ hr⟩
      · obtain ⟨i,hi⟩ := (old.covers x).mpr (by omega)
        exact ⟨Fin.castAdd d i,(fl i).symm ▸ (memH i x).mpr (Or.inr (Or.inl hi))⟩

end Erdos473CleanShell

end

section

/- Strong induction for the finite prime-sum Hamilton path from arithmetic shell steps. -/

namespace Erdos473MatchingInduction

open Erdos473CleanShell Erdos473CoinPaths

def Solvable (n k : ℕ) : Prop := ∀ N, n≤N → Boundary N n k → PathAt N

theorem solve_of_steps {B : ℕ} {C : ℝ}
    (small : ∀ n k, 2≤n → n≤B → 2*k≤n → (k≤3 ∨ 10000*k≤n) → Solvable n k)
    (big : ∀ n k, B<n → 2≤n → SizeBound C n k → 10000*k≤n → BigStep C n k)
    (n k : ℕ) (hn : 2≤n) (cap : SizeBound C n k) (thin : 10000*k≤n) :
    Solvable n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases low : n≤B
    · exact small n k hn low (by omega) (Or.inr thin)
    intro N hN old
    cases big n k (by omega) hn cap thin with
    | grow u t d size hd room p q step =>
      obtain ⟨lt,lo,cap',thin'⟩ := step
      obtain ⟨out⟩ := expand old hN size hd room p q
      exact ih _ lt _ lo cap' thin' N (by omega) out
    | shrink u t d e size hd room space de p q r step =>
      obtain ⟨lt,lo,cap',thin'⟩ := step
      obtain ⟨out⟩ := triple_contract old hN size hd room space de p q r
      exact ih _ lt _ lo cap' thin' N (by omega) out

theorem finite_of_steps {B : ℕ} {C : ℝ} (positive : 0≤C)
    (small : ∀ n k, 2≤n → n≤B → 2*k≤n → (k≤3 ∨ 10000*k≤n) → Solvable n k)
    (big : ∀ n k, B<n → 2≤n → SizeBound C n k → 10000*k≤n → BigStep C n k) :
    Erdos473.FiniteStatement := by
  intro n hn
  have c : SizeBound C n 0 := by
    unfold SizeBound
    have h : 1≤2*(n:ℝ) := by exact_mod_cast (show 1≤2*n by omega)
    simpa using mul_nonneg positive (pow_nonneg (Real.log_nonneg h) 3)
  exact solve_of_steps small big n 0 hn c (by omega) n le_rfl (emptyBoundary n)

end Erdos473MatchingInduction

end

section

/- Interpret each verified finite-state move as an actual prime-sum Hamiltonian construction. -/

namespace Erdos473MatchingInduction

open Erdos473CleanShell Erdos473CoinPaths

/-- Recover shell parameters from the more compact p/2 room inequality. -/
lemma parameters {n k p d : ℕ} (np : n<p) (room : p/2+2*k+d≤n) (dp : 0<d) (pr : p.Prime) :
    let u := p-n-1
    let t := n-p/2
    n=u+2*t ∧ 2*k+d≤t ∧ n+u+1=p := by
  have odd := pr.eq_two_or_odd.resolve_left (by rintro rfl; omega)
  dsimp
  omega

theorem finite_expand (n k p : ℕ) (np : n<p) (room : p/2+2*k+1≤n)
    (pr : p.Prime) (q : (p+2).Prime) (ih : Solvable (p-n-1+2*k+2) (k+1)) :
    Solvable n k := by
  obtain ⟨size,width,pe⟩ := parameters np room (by decide : 0<1) pr
  intro N hN old
  obtain ⟨out⟩ := expand old hN size (by decide : 0<1) width (by simpa [pe]) (by simpa [pe])
  exact ih N (by omega) out

theorem finite_three (n p : ℕ) (np : n<p) (room : p/2+7≤n)
    (pr : p.Prime) (q : (p+2).Prime) (r : (p+6).Prime)
    (ih : Solvable (p-n-1+6) 2) : Solvable n 3 := by
  have room' : p/2+2*3+1≤n := by omega
  obtain ⟨size,width,pe⟩ := parameters np room' (by decide : 0<1) pr
  intro N hN old
  let off (a : Fin (1+1)) := 2*a.val
  obtain ⟨out⟩ := contract old hN size (by decide : 0<1) width (by simpa [pe]) (by simpa [pe]) off
    (fun i => by dsimp [off]; omega) (fun a b h => by dsimp [off]; omega)
    (fun a => by
      rcases a with ⟨a,ha⟩
      interval_cases a <;> simp [off,pe,q,r])
  exact ih N (by omega) out

theorem finite_contract (n k p d e : ℕ) (np : n<p) (room : p/2+2*k+d≤n)
    (hd : 0<d) (de : d≤e) (space : 2*d+e≤k) (pr : p.Prime)
    (q : (p+2*d).Prime) (r : (p+2*d+2*e).Prime)
    (ih : Solvable (p-n-1+2*k) (k-d)) : Solvable n k := by
  obtain ⟨size,width,pe⟩ := parameters np room hd pr
  intro N hN old
  obtain ⟨out⟩ := triple_contract old hN size hd width space de
    (by simpa [pe]) (by simpa [pe]) (by simpa [pe])
  exact ih N (by omega) out

end Erdos473MatchingInduction

end

section

/- Every small boundary can be joined using the certified schedule for its endpoint pairing. -/
namespace Erdos473SmallSeed
open Erdos473CleanShell Erdos473MatchingInduction

theorem all (n k : ℕ) (hn : n≤56) (hk : k≤3) (room : 2*k≤n) : Solvable n k := by
  intro N hN old
  obtain ⟨s, hs⟩ := Erdos473MatchingSchedule.permutation_upto_three hn hk room old.pairing
  exact old.finite_of_schedule hN room s hs

end Erdos473SmallSeed

end
