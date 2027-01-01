import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Pointwise

namespace Relay

/-! ## A finite form of the restricted-sum lemma

All estimates use natural numbers. A graph has at most N vertices on each
side and at least N²/K edges. Internal vertices of walks always range
over the original parts.
-/

open scoped Classical
noncomputable section

variable {α β γ : Type*}

/-- Neighbours of a left vertex, restricted to a specified right part. -/
def nbr (R : α → β → Prop) (Y : Finset β) (x : α) := Y.filter (R x)

lemma mem_nbr {R : α → β → Prop} {Y : Finset β} {x : α} {y : β} :
    y ∈ nbr R Y x ↔ y ∈ Y ∧ R x y := mem_filter

/-- Number of edges in a rectangle. -/
def edges (R : α → β → Prop) (X : Finset α) (Y : Finset β) : ℕ :=
  ∑ x ∈ X, #(nbr R Y x)

theorem edges_card (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    edges R X Y = #((X ×ˢ Y).filter fun p => R p.1 p.2) := by
  simp only [edges, nbr, card_filter, sum_product]

theorem edges_flip (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    edges R X Y = edges (fun y x => R x y) Y X := by
  simp only [edges, nbr, card_filter]
  exact sum_comm

lemma edges_le (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    edges R X Y ≤ #X * #Y := by
  rw [edges_card, ← card_product]
  exact card_filter_le ..

private lemma moment (X : Finset α) (f : α → ℕ) :
    (∑ x ∈ X, f x) ^ 2 ≤ #X * ∑ x ∈ X, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℕ)) f

/-- Count wedges by their right endpoint, then by their left centre. -/
lemma wedges (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    ∑ y ∈ Y, edges R (nbr (fun y x => R x y) X y) Y = ∑ x ∈ X, #(nbr R Y x) ^ 2 := by
  simp only [edges, nbr, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter (R x) (fun _ => #(Y.filter (R x))), sum_const, nsmul_eq_mul, Nat.cast_id, sq]

private def both (R : α → β → Prop) (x a : α) (b : β) := R x b ∧ R a b

def common (R : α → β → Prop) (Y : Finset β) (x z : α) : Finset β :=
  nbr (both R x) Y z

/-- Count marked ordered pairs inside neighbourhoods with multiplicity. -/
lemma pair_count (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    (P : α → α → Prop) :
    ∑ y ∈ Y, edges P (nbr (fun y x => R x y) X y) (nbr (fun y x => R x y) X y) =
      ∑ x ∈ X, ∑ z ∈ nbr P X x, #(common R Y x z) := by
  simp only [edges, nbr, card_filter, sum_filter, common, both]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  refine sum_congr rfl fun y _ => ?_
  by_cases a : R x y <;> by_cases b : R z y <;> by_cases c : P x z <;>
    simp [a, b, c]

private lemma choose_row (Y : Finset β) (f g : β → ℕ)
    (hy : Y.Nonempty) (h : ∑ y ∈ Y, f y ≤ ∑ y ∈ Y, g y) :
    ∃ y ∈ Y, f y ≤ g y := by
  by_contra! h'
  exact (not_lt_of_ge h) (sum_lt_sum_of_nonempty hy h')

/-- A neighbourhood rich in incident edges after charging each bad pair.
Averaging the two counts together avoids any minimum-degree premise. -/
private lemma neighbourhood (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    {N K B : ℕ} (hn : 0 < N) (hx : #X ≤ N) (hy : #Y ≤ N)
    (he : N ^ 2 ≤ K * edges R X Y)
    (P : α → α → Prop) (hp : ∀ x z, P x z → B * #(common R Y x z) ≤ N) :
    ∃ U ⊆ X, N ^ 2 + B * edges P U U ≤ 2 * K ^ 2 * edges R U Y := by
  let U := nbr (fun y x => R x y) X
  have yn : Y.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at he
    simp [edges, nbr] at he
    omega
  have bad : B * (∑ y ∈ Y, edges P (U y) (U y)) ≤ N ^ 3 := by
    dsimp only [U]
    rw [pair_count, mul_sum]
    calc
      _ ≤ ∑ _x ∈ X, N * N := by
        refine sum_le_sum fun x _ => ?_
        rw [mul_sum]
        calc
          _ ≤ ∑ _z ∈ nbr P X x, N :=
            sum_le_sum fun z hz => hp x z (mem_filter.mp hz).2
          _ = #(nbr P X x) * N := by simp
          _ ≤ N * N := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hx)
      _ = #X * (N * N) := by simp
      _ ≤ N * (N * N) := Nat.mul_le_mul_right _ hx
      _ = N ^ 3 := by ring
  have many : N ^ 3 ≤ K ^ 2 * ∑ y ∈ Y, edges R (U y) Y := by
    dsimp only [U]
    rw [wedges]
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = (N ^ 2) ^ 2 := by ring
      _ ≤ (K * edges R X Y) ^ 2 := Nat.pow_le_pow_left he _
      _ = K ^ 2 * edges R X Y ^ 2 := mul_pow ..
      _ ≤ K ^ 2 * (N * ∑ x ∈ X, #(nbr R Y x) ^ 2) :=
        Nat.mul_le_mul_left _ ((moment X _).trans (Nat.mul_le_mul_right _ hx))
      _ = _ := by ring
  have avg : ∑ y ∈ Y, (N ^ 2 + B * edges P (U y) (U y)) ≤
      ∑ y ∈ Y, 2 * K ^ 2 * edges R (U y) Y := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, ← mul_sum, mul_assoc 2]
    have h : #Y * N ^ 2 ≤ N ^ 3 := by
      rw [show N ^ 3 = N * N ^ 2 by ring]
      exact Nat.mul_le_mul_right _ hy
    omega
  obtain ⟨y, _, h⟩ := choose_row Y _ _ yn avg
  exact ⟨U y, filter_subset .., h⟩

private lemma trim_left (R : α → β → Prop) (P : α → α → Prop)
    (U : Finset α) (Y : Finset β) {N T : ℕ} (hy : #Y ≤ N) :
    edges R U Y ≤ edges R (U.filter fun x => T * #(nbr P U x) ≤ N) Y +
      T * edges P U U := by
  unfold edges
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split
  · exact Nat.le_add_right ..
  · exact ((card_filter_le ..).trans hy).trans (by omega)

private lemma trim_right (R : α → β → Prop)
    (A : Finset α) (Y : Finset β) {N T : ℕ} (hy : #Y ≤ N) :
    T * edges R A Y ≤
      T * edges R A (Y.filter fun y => N ≤ T * #(nbr (fun b a => R a b) A y)) + N ^ 2 := by
  rw [edges_flip R A Y, edges_flip R A (filter _ Y)]
  unfold edges
  rw [sum_filter, mul_sum, mul_sum]
  have h : (∑ _y ∈ Y, N) ≤ N ^ 2 := by
    simpa [sq] using Nat.mul_le_mul_right N hy
  refine le_trans ?_ (Nat.add_le_add_left h _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split
  · exact Nat.le_add_right ..
  · rw [Nat.mul_zero, zero_add]
    omega

/-- Possible middle vertices of x,b,a,y, in the order (a,b). -/
def walks (R : α → β → Prop) (X : Finset α) (Y : Finset β) (x : α) (y : β) :=
  (X ×ˢ Y).filter fun p => R x p.2 ∧ R p.1 p.2 ∧ R p.1 y

private lemma count_walks (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    (U A : Finset α) (ha : A ⊆ U) (hu : U ⊆ X)
    {N D B : ℕ} (x : α) (y : β)
    (hx : 16 * D * #(nbr (fun a z => B * #(common R Y a z) < N) U x) ≤ N)
    (hy : N ≤ 8 * D * #(nbr (fun b a => R a b) A y)) :
    N ^ 2 ≤ 16 * D * B * #(walks R X Y x y) := by
  have hx' : 16 * D * #(U.filter fun z => B * #(common R Y x z) < N) ≤ N := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hx
    intro z hz
    exact mem_nbr.mpr (mem_filter.mp hz)
  let V := nbr (fun b a => R a b) A y
  let G := V.filter fun z => ¬ B * #(common R Y x z) < N
  have nv : #(V.filter fun z => B * #(common R Y x z) < N) + #G = #V :=
    card_filter_add_card_filter_not _
  have sub : V ⊆ U := (filter_subset ..).trans ha
  have few := (Nat.mul_le_mul_left (16 * D) (card_le_card (filter_subset_filter
    (fun z => B * #(common R Y x z) < N) sub))).trans hx'
  have ng : N ≤ 16 * D * #G := by
    change N ≤ 8 * D * #V at hy
    rw [← nv, mul_add] at hy
    rw [mul_assoc 16] at few ⊢
    rw [mul_assoc 8, mul_assoc 8] at hy
    omega
  let S := both R x
  have hw : edges S G Y ≤ #(walks R X Y x y) := by
    rw [edges_card]
    apply card_le_card
    intro p hp
    obtain ⟨hp', h⟩ := mem_filter.mp hp
    obtain ⟨hg, hb⟩ := mem_product.mp hp'
    have hv := (mem_filter.mp hg).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu (sub hv), hb⟩, h.1, h.2, (mem_filter.mp hv).2⟩
  have hcount : #G * N ≤ B * edges S G Y := by
    unfold edges
    rw [mul_sum]
    calc
      _ = ∑ _z ∈ G, N := by simp
      _ ≤ _ := sum_le_sum fun z hz => Nat.le_of_not_lt (mem_filter.mp hz).2
  calc
    _ = N * N := sq _
    _ ≤ 16 * D * #G * N := Nat.mul_le_mul_right _ ng
    _ = 16 * D * (#G * N) := mul_assoc ..
    _ ≤ 16 * D * (B * #(walks R X Y x y)) :=
      Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_left _ hw))
    _ = _ := (mul_assoc ..).symm

/-- Dense bipartite graphs contain a rectangle with many original edges
and many length-three walks for *every* pair of opposite endpoints. -/
theorem walk_rectangle (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    {N K : ℕ} (hn : 0 < N) (hx : #X ≤ N) (hy : #Y ≤ N)
    (he : N ^ 2 ≤ K * edges R X Y) :
    ∃ A ⊆ X, ∃ C ⊆ Y, N ^ 2 ≤ 4 * K ^ 2 * edges R A C ∧
      ∀ x ∈ A, ∀ y ∈ C, N ^ 2 ≤ 512 * K ^ 6 * #(walks R X Y x y) := by
  let D := K ^ 2
  let B := 32 * D ^ 2
  let P := fun x z => B * #(common R Y x z) < N
  obtain ⟨U, hu, mass⟩ := neighbourhood R X Y hn hx hy he P
    (B := B) (fun _ _ h => Nat.le_of_lt h)
  let A := U.filter fun x => 16 * D * #(nbr P U x) ≤ N
  let C := Y.filter fun y => N ≤ 8 * D * #(nbr (fun b a => R a b) A y)
  have ha : A ⊆ U := filter_subset ..
  refine ⟨A, ha.trans hu, C, filter_subset .., ?_, ?_⟩
  · have l : edges R U Y ≤ edges R A Y + 16 * D * edges P U U :=
      trim_left R P U Y hy
    have r : 8 * D * edges R A Y ≤ 8 * D * edges R A C + N ^ 2 :=
      trim_right R A Y hy
    change N ^ 2 + 32 * D ^ 2 * edges P U U ≤ 2 * D * edges R U Y at mass
    change N ^ 2 ≤ 4 * D * edges R A C
    linarith only [mass, r, Nat.mul_le_mul_left (2 * D) l, Nat.zero_le (N ^ 2)]
  · intro x hx' y hy'
    rw [show 512 * K ^ 6 = 16 * D * B by unfold B D; ring]
    exact count_walks R X Y U A ha hu x y (mem_filter.mp hx').2 (mem_filter.mp hy').2

/-- Distinct decoded labels use disjoint sets of records. -/
lemma records [DecidableEq α] (S : Finset α) (T : Finset β) (f : β → α) {L K : ℕ}
    (h : ∀ s ∈ S, L ≤ K * #(T.filter fun t => f t = s)) :
    #S * L ≤ K * #T := by
  calc
    _ = ∑ _s ∈ S, L := by simp
    _ ≤ ∑ s ∈ S, K * #(T.filter fun t => f t = s) := sum_le_sum h
    _ ≤ _ := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (card_filter_le ..)

section Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A record is the triple of successive edge sums. Its alternating sum
recovers the endpoint sum. With endpoints fixed, it also recovers the walk. -/
lemma walk_records (R : G → G → Prop) (X Y S : Finset G)
    (hs : ∀ x ∈ X, ∀ y ∈ Y, R x y → x + y ∈ S)
    (x : G) (hx : x ∈ X) (y : G) (hy : y ∈ Y) :
    #(walks R X Y x y) ≤ #((S ×ˢ S ×ˢ S).filter fun t =>
      t.1 - t.2.1 + t.2.2 = x + y) := by
  apply card_le_card_of_injOn (fun p => (x + p.2, p.1 + p.2, p.1 + y))
  · intro p hp
    obtain ⟨h, h₁, h₂, h₃⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hs x hx _ hb h₁,
      mem_product.mpr ⟨hs _ ha _ hb h₂, hs _ ha y hy h₃⟩⟩, ?_⟩
    change x + p.2 - (p.1 + p.2) + (p.1 + y) = x + y
    rw [add_sub_add_right_eq_sub, ← add_assoc, sub_add_cancel]
  · intro a _ b _ h
    exact Prod.ext (add_right_cancel (congrArg (fun t : G × G × G => t.2.2) h))
      (add_left_cancel (congrArg Prod.fst h))

/-- Quantitative version of the paper's walk lemma. Only sums on edges
are assumed to lie in S. The conclusion controls the full sumset. -/
theorem restricted_sums (R : G → G → Prop) (X Y S : Finset G)
    {N K : ℕ} (hn : 0 < N) (hx : #X ≤ N) (hy : #Y ≤ N)
    (he : N ^ 2 ≤ K * edges R X Y)
    (hs : ∀ x ∈ X, ∀ y ∈ Y, R x y → x + y ∈ S) :
    ∃ A ⊆ X, ∃ C ⊆ Y, N ^ 2 ≤ 4 * K ^ 2 * edges R A C ∧
      #(A + C) * N ^ 2 ≤ 512 * K ^ 6 * #S ^ 3 := by
  obtain ⟨A, ha, C, hc, h, hw⟩ := walk_rectangle R X Y hn hx hy he
  refine ⟨A, ha, C, hc, h, ?_⟩
  rw [show #S ^ 3 = #(S ×ˢ S ×ˢ S) by simp [pow_succ, mul_assoc]]
  apply records _ _ (fun t => t.1 - t.2.1 + t.2.2)
  intro s hs'
  obtain ⟨x, hxa, y, hyc, rfl⟩ := mem_add.mp hs'
  exact (hw x hxa y hyc).trans (Nat.mul_le_mul_left _
    (walk_records R X Y S hs x (ha hxa) y (hc hyc)))

/-- Ruzsa's estimate in the form used for a single off-diagonal leaf. -/
lemma difference_bound (A C : Finset G) : #(A - A) * #C ≤ #(A + C) ^ 2 := by
  rw [sq, ← card_product (A + C) (A + C), ← one_mul (#(_ ×ˢ _))]
  apply records _ _ (fun p : G × G => p.1 - p.2)
  intro s hs
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hs
  rw [one_mul]
  apply card_le_card_of_injOn (fun z => (x + z, y + z))
  · intro z hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_add.mpr ⟨x, hx, z, hz, rfl⟩,
      mem_add.mpr ⟨y, hy, z, hz, rfl⟩⟩, add_sub_add_right_eq_sub ..⟩
  · intro a _ b _ h
    exact add_left_cancel (congrArg Prod.fst h)

end Additive
#print axioms walk_rectangle
#print axioms restricted_sums
#print axioms difference_bound

/-! ## Four corners on the original variables -/

/-- The opposite corners available from a base edge (x,y). -/
def opposite (R : α → β → Prop) (X : Finset α) (Y : Finset β) (x : α) (y : β) :=
  edges R (nbr (fun b a => R a b) X y) (nbr R Y x)

lemma corners_count (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    edges R X Y ^ 4 ≤ (#X * #Y) ^ 2 *
      (∑ x ∈ X, ∑ y ∈ nbr R Y x, opposite R X Y x y) := by
  let c := fun p : α × α => #(common R Y p.1 p.2)
  have paths : ∑ y ∈ Y, #(nbr (fun b a => R a b) X y) ^ 2 =
      ∑ p ∈ X ×ˢ X, c p := by
    rw [sum_product]
    simpa [edges, nbr, sq, c] using pair_count R X Y (fun _ _ => True)
  have boxes : ∑ x ∈ X, ∑ y ∈ nbr R Y x, opposite R X Y x y =
      ∑ p ∈ X ×ˢ X, c p ^ 2 := by
    rw [sum_product]
    refine sum_congr rfl fun x _ => ?_
    unfold opposite
    rw [wedges]
    refine sum_congr rfl fun z _ => ?_
    have eq : nbr R (nbr R Y x) z = common R Y x z := by
      ext b
      simp only [common, mem_nbr, both, and_assoc]
    rw [eq]
  rw [boxes]
  have h : edges R X Y ^ 2 ≤ #Y * ∑ p ∈ X ×ˢ X, c p := by
    rw [edges_flip, ← paths]
    exact moment Y _
  calc
    _ = (edges R X Y ^ 2) ^ 2 := by ring
    _ ≤ (#Y * ∑ p ∈ X ×ˢ X, c p) ^ 2 := Nat.pow_le_pow_left h _
    _ = #Y ^ 2 * (∑ p ∈ X ×ˢ X, c p) ^ 2 := mul_pow ..
    _ ≤ _ := by
      have m := Nat.mul_le_mul_left (#Y ^ 2) (moment (X ×ˢ X) c)
      rw [card_product] at m
      exact m.trans_eq (by ring)

/-- Fix a base corner while retaining the cube of the original density
among opposite pairs. Both mixed corners and the opposite edge are required. -/
theorem four_corners (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    (he : 0 < edges R X Y) :
    ∃ x ∈ X, ∃ y ∈ Y, R x y ∧
      edges R X Y ^ 3 ≤ (#X * #Y) ^ 2 * opposite R X Y x y := by
  let T := X.sigma (nbr R Y)
  have ht : #T = edges R X Y := card_sigma ..
  have hn : T.Nonempty := card_pos.mp (ht.symm ▸ he : 0 < #T)
  have h : ∑ _p ∈ T, edges R X Y ^ 3 ≤
      ∑ p ∈ T, (#X * #Y) ^ 2 * opposite R X Y p.1 p.2 := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, ht, ← mul_sum]
    unfold T
    rw [sum_sigma, show edges R X Y * edges R X Y ^ 3 = edges R X Y ^ 4 by ring]
    exact corners_count R X Y
  obtain ⟨⟨x,y⟩, hp, hm⟩ := choose_row T _ _ hn h
  obtain ⟨hx, hy⟩ := mem_sigma.mp hp
  exact ⟨x, hx, y, (mem_nbr.mp hy).1, (mem_nbr.mp hy).2, hm⟩

#print axioms four_corners

/-! ## Passing from words to distinct paired contributions -/

def fibre [DecidableEq γ] (f : α → γ) (X : Finset α) (z : γ) :=
  X.filter fun x => f x = z

lemma fibre_bound [DecidableEq γ] (f : α → γ) (X : Finset α) (A : Finset γ)
    (h : ∀ x ∈ X, f x ∈ A) {F : ℕ} (hf : ∀ z, #(fibre f X z) ≤ F) :
    #X ≤ #A * F := by
  calc
    _ = ∑ z ∈ A, #(fibre f X z) := card_eq_sum_card_fiberwise (f := f) h
    _ ≤ ∑ _z ∈ A, F := sum_le_sum fun z _ => hf z
    _ = _ := by simp

/-- Select one quotient class by counting original edges. -/
lemma slice [DecidableEq γ] (R : α → β → Prop) (X : Finset α) (Y : Finset β)
    (q : β → γ) (I : Finset γ) (hi : I.Nonempty) (hq : ∀ y ∈ Y, q y ∈ I) :
    ∃ i ∈ I, edges R X Y ≤ #I * edges R X (fibre q Y i) := by
  have h : ∑ i ∈ I, edges R X (fibre q Y i) = edges R X Y := by
    simp only [edges_flip R X]
    exact sum_fiberwise_of_maps_to hq (fun y => #(nbr (fun b a => R a b) X y))
  apply choose_row I _ _ hi
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, h]

section Leaf

variable {G : Type*} [DecidableEq G]

/-- Compare a graph on words to a graph on their values. The left side
retains only values having at least F/(2K) preimages. -/
private lemma popular (R : α → β → Prop) (U : Finset α) (V : Finset β)
    (f : α → G) (g : β → G) (P : G → G → Prop)
    {N F H K : ℕ} (hu : #(U.image f) ≤ N) (hv : #(V.image g) ≤ N)
    (hf : ∀ x, #(fibre f U x) ≤ F) (hg : ∀ y, #(fibre g V y) ≤ H)
    (hr : ∀ x ∈ U, ∀ y ∈ V, R x y → P (f x) (g y))
    (hfh : 0 < F * H) (he : N ^ 2 * (F * H) ≤ K * edges R U V) :
    ∃ A ⊆ U.image f, (∀ a ∈ A, F ≤ 2 * K * #(fibre f U a)) ∧
      N ^ 2 ≤ 2 * K * edges P A (V.image g) := by
  let A := U.image f
  let C := V.image g
  let m := fun a => #(fibre f U a)
  let d := fun a => #(nbr P C a)
  let good := fun a => F ≤ 2 * K * m a
  have upper : edges R U V ≤ (∑ a ∈ A, m a * d a) * H := by
    calc
      _ ≤ ∑ x ∈ U, d (f x) * H := by
        refine sum_le_sum fun x hx => fibre_bound g _ (nbr P C (f x)) ?_ ?_
        · intro y hy
          obtain ⟨hy', e⟩ := mem_nbr.mp hy
          exact mem_nbr.mpr ⟨mem_image_of_mem g hy', hr x hx y hy' e⟩
        · intro z
          refine le_trans (card_le_card ?_) (hg z)
          exact filter_subset_filter _ (filter_subset ..)
      _ = _ := by
        rw [← sum_mul, ← sum_fiberwise_of_maps_to (t := A)
          (g := f) (fun x hx => mem_image_of_mem f hx) (fun x => d (f x))]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        calc
          _ = ∑ _x ∈ fibre f U a, d a := sum_congr rfl fun x hx =>
            congrArg d (mem_filter.mp hx).2
          _ = _ := by simp [m]
  have weight : 2 * K * (∑ a ∈ A, m a * d a) ≤
      N ^ 2 * F + 2 * K * F * edges P (A.filter good) C := by
    have h : ∑ _a ∈ A, F * N ≤ N ^ 2 * F := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      exact (Nat.mul_le_mul_right (F * N) hu).trans_eq (by ring)
    refine le_trans ?_ (Nat.add_le_add_right h _)
    unfold edges
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    split
    · exact (Nat.mul_le_mul_left (2 * K) (Nat.mul_le_mul_right (d a) (hf a))).trans
        (by rw [← mul_assoc]; exact Nat.le_add_left ..)
    · next hn =>
        rw [mul_zero, add_zero, ← mul_assoc]
        exact Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_not_ge hn)) ((card_filter_le ..).trans hv)
  refine ⟨A.filter good, filter_subset .., fun _ h => (mem_filter.mp h).2, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hfh
  have bound := (Nat.mul_le_mul_left (2 * K) upper)
  have b := Nat.mul_le_mul_right H weight
  linarith only [he, bound, b]

variable [AddCommGroup G]

private lemma large_side {N D a b : ℕ} (hn : 0 < N)
    (hb : b ≤ N) (h : N ^ 2 ≤ D * (a * b)) : N ≤ D * a := by
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [← sq, mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))

/-- With the restricted sums also bounded by N, extract a large left
part with small full difference set. -/
theorem small_difference (R : G → G → Prop) (X Y S : Finset G)
    {N K : ℕ} (hn : 0 < N) (hx : #X ≤ N) (hy : #Y ≤ N) (hs : #S ≤ N)
    (he : N ^ 2 ≤ K * edges R X Y)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, R x y → x + y ∈ S) :
    ∃ A ⊆ X, N ≤ 4 * K ^ 2 * #A ∧
      #(A - A) ≤ 4 * K ^ 2 * (512 * K ^ 6) ^ 2 * N := by
  obtain ⟨A, ha, C, hc, h, b⟩ := restricted_sums R X Y S hn hx hy he hr
  have hh := h.trans (Nat.mul_le_mul_left _ (edges_le R A C))
  have hA := large_side hn ((card_le_card hc).trans hy) hh
  rw [mul_comm #A #C] at hh
  have hC := large_side hn ((card_le_card ha).trans hx) hh
  have hsum : #(A + C) ≤ 512 * K ^ 6 * N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) hn)
    exact (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 3))).trans_eq (by ring)
  refine ⟨A, ha, hA, Nat.le_of_mul_le_mul_right ?_ hn⟩
  calc
    _ ≤ #(A - A) * (4 * K ^ 2 * #C) := Nat.mul_le_mul_left _ hC
    _ = 4 * K ^ 2 * (#(A - A) * #C) := by ring
    _ ≤ 4 * K ^ 2 * (512 * K ^ 6 * N) ^ 2 := Nat.mul_le_mul_left _
      ((difference_bound A C).trans (Nat.pow_le_pow_left hsum 2))
    _ = _ := by ring

/-- Finite one-leaf extraction. X indexes words and Y indexes tuples of
the remaining words. Their contributions f and g need not be injective.
The bounds on mixed corners are conditional on the fixed opposite word.
The class label q can be the first component of g modulo the leaf image. -/
theorem leaf_selection [DecidableEq γ] (X : Finset α) (Y : Finset β)
    (R : α → β → Prop) (f : α → G) (g : β → G)
    (q : β → γ) (I : Finset γ) (S : γ → Finset G)
    {N F H K : ℕ} (hn : 0 < N) (hfh : 0 < F * H)
    (he : 0 < edges R X Y) (hq : ∀ y ∈ Y, q y ∈ I)
    (hf : ∀ a, #(fibre f X a) ≤ F) (hg : ∀ b, #(fibre g Y b) ≤ H)
    (hx : ∀ y ∈ Y, #((nbr (fun b a => R a b) X y).image f) ≤ N)
    (hy : ∀ x ∈ X, ∀ i ∈ I, #((fibre q (nbr R Y x) i).image g) ≤ N)
    (hs : ∀ i ∈ I, #(S i) ≤ N)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, R x y → f x + g y ∈ S (q y))
    (hd : (#X * #Y) ^ 2 * (#I * (N ^ 2 * (F * H))) ≤ K * edges R X Y ^ 3) :
    ∃ Z ⊆ X, N * F ≤ 4 * (2 * K) ^ 2 * (2 * K) * #Z ∧
      N ≤ 4 * (2 * K) ^ 2 * #(Z.image f) ∧ #(Z.image f) ≤ N ∧
      #(Z.image f - Z.image f) ≤ 4 * (2 * K) ^ 2 * (512 * (2 * K) ^ 6) ^ 2 * N := by
  obtain ⟨x, hxx, y, hyy, _, hc⟩ := four_corners R X Y he
  let U := nbr (fun b a => R a b) X y
  have hu : U ⊆ X := filter_subset ..
  have hi : I.Nonempty := ⟨q y, hq y hyy⟩
  obtain ⟨i, hii, hi'⟩ := slice R U (nbr R Y x) q I hi
    (fun b hb => hq b (mem_nbr.mp hb).1)
  let V := fibre q (nbr R Y x) i
  have hv : V ⊆ Y := (filter_subset ..).trans (filter_subset ..)
  have density : N ^ 2 * (F * H) ≤ K * edges R U V := by
    have pos : 0 < (#X * #Y) ^ 2 := Nat.pow_pos (he.trans_le (edges_le R X Y))
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hi)
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ K * edges R X Y ^ 3 := hd
      _ ≤ K * ((#X * #Y) ^ 2 * (#I * edges R U V)) :=
        Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ hi'))
      _ = _ := by ring
  let P := fun a b => a + b ∈ S i
  have rel : ∀ a ∈ U, ∀ b ∈ V, R a b → P (f a) (g b) := by
    intro a ha b hb hab
    have eq : q b = i := (mem_filter.mp hb).2
    unfold P
    exact eq ▸ hr a (hu ha) b (hv hb) hab
  obtain ⟨A, ha, hm, heavy⟩ := popular R U V f g P (hx y hyy) (hy x hxx i hii)
    (fun a => (card_le_card (filter_subset_filter _ hu)).trans (hf a))
    (fun b => (card_le_card (filter_subset_filter _ hv)).trans (hg b))
    rel hfh density
  obtain ⟨B, hb, size, diff⟩ := small_difference P A (V.image g) (S i) hn
    ((card_le_card ha).trans (hx y hyy)) (hy x hxx i hii) (hs i hii) heavy
    (fun _ _ _ _ h => h)
  let Z := U.filter fun a => f a ∈ B
  have img : Z.image f = B := by
    ext b
    constructor
    · intro h
      obtain ⟨a, hz, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hz).2
    · intro h
      obtain ⟨a, hau, rfl⟩ := mem_image.mp (ha (hb h))
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hau, h⟩)
  have pull : #B * F ≤ 2 * K * #Z := by
    calc
      _ = ∑ _b ∈ B, F := by simp
      _ ≤ ∑ b ∈ B, 2 * K * #(fibre f U b) := sum_le_sum fun b h => hm b (hb h)
      _ = _ := by rw [← mul_sum]; exact congrArg _ (sum_card_fiberwise_eq_card_filter U B f)
  refine ⟨Z, (filter_subset ..).trans hu, ?_, ?_⟩
  · calc
      _ ≤ 4 * (2 * K) ^ 2 * #B * F := Nat.mul_le_mul_right _ size
      _ = 4 * (2 * K) ^ 2 * (#B * F) := mul_assoc ..
      _ ≤ _ := (Nat.mul_le_mul_left _ pull).trans_eq (mul_assoc ..).symm
  · rw [img]
    exact ⟨size, (card_le_card (hb.trans ha)).trans (hx y hyy), diff⟩

end Leaf
#print axioms small_difference
#print axioms leaf_selection

section Probes

variable {G δ : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq γ] [DecidableEq δ]

/-- One off-diagonal leaf, with numerical inputs at the level of the
paired row set Q. The quotient q is unchanged by adding a leaf value.
Inside each quotient class the probe p separates points up to D choices. -/
theorem leaf_from_probes (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    (f : α → G) (g : β → G) (Q : Finset G) (q : G → γ) (p : G → δ)
    {N F H K D : ℕ} (hn : 0 < N) (hfh : 0 < F * H)
    (he : 0 < edges R X Y)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, R x y → f x + g y ∈ Q)
    (hq : ∀ x ∈ X, ∀ y ∈ Y, q (f x + g y) = q (g y))
    (hp : #(Q.image p) * D ≤ N)
    (hdp : ∀ i z, #(fibre p (fibre q Q i) z) ≤ D)
    (hf : ∀ a, #(fibre f X a) ≤ F) (hg : ∀ b, #(fibre g Y b) ≤ H)
    (hd : (#X * #Y) ^ 2 * (#(Y.image (q ∘ g)) * (N ^ 2 * (F * H))) ≤
      K * edges R X Y ^ 3) :
    ∃ Z ⊆ X, N * F ≤ 4 * (2 * K) ^ 2 * (2 * K) * #Z ∧
      N ≤ 4 * (2 * K) ^ 2 * #(Z.image f) ∧ #(Z.image f) ≤ N ∧
      #(Z.image f - Z.image f) ≤ 4 * (2 * K) ^ 2 * (512 * (2 * K) ^ 6) ^ 2 * N := by
  have cap (i : γ) : #(fibre q Q i) ≤ N :=
    (fibre_bound p _ (Q.image p) (fun a ha => mem_image_of_mem p (mem_filter.mp ha).1)
      (hdp i)).trans hp
  have edge (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (h : R x y) :
      f x + g y ∈ fibre q Q (q (g y)) := mem_filter.mpr ⟨hr x hx y hy h, hq x hx y hy⟩
  refine leaf_selection X Y R f g (q ∘ g) (Y.image (q ∘ g)) (fibre q Q)
    hn hfh he (fun _ hy => mem_image_of_mem _ hy) hf hg ?_ ?_
    (fun i _ => cap i) edge hd
  · intro y hy
    refine le_trans (card_le_card_of_injOn (fun a => a + g y) ?_ ?_) (cap (q (g y)))
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨h, e⟩ := mem_nbr.mp hx
      exact edge x h y hy e
    · exact fun _ _ _ _ h => add_right_cancel h
  · intro x hx i _
    refine le_trans (card_le_card_of_injOn (fun b => f x + b) ?_ ?_) (cap i)
    · intro b hb
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      obtain ⟨h, eq⟩ := mem_filter.mp hy
      obtain ⟨hy', e⟩ := mem_nbr.mp h
      change q (g y) = i at eq
      rw [← eq]
      exact edge x hx y hy' e
    · exact fun _ _ _ _ h => add_left_cancel h

end Probes
#print axioms leaf_from_probes

/-! ## Independent sums and comparison of ranks -/

section Images

variable {G J : Type*} [AddCommGroup G] [AddCommGroup J]
    [DecidableEq G] [DecidableEq J]

/-- Pass from the image of a restricted subset S to the image of B.
For the product of leaf sets A use B = A and B = A - A. -/
theorem dense_image (f : G →+ J) (A B S : Finset G) (hs : S ⊆ A) :
    #(B.image f) * #S ≤ #(B - A) * #(S.image f) := by
  rw [← card_product (B - A) (S.image f), ← one_mul (#(_ ×ˢ _))]
  apply records _ _ (fun p : G × J => f p.1 + p.2)
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  rw [one_mul]
  apply card_le_card_of_injOn (fun s => (b - s, f s))
  · intro s h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub_mem_sub hb (hs h), mem_image_of_mem f h⟩,
      by change f (b - s) + f s = f b; rw [map_sub, sub_add_cancel]⟩
  · intro a _ b' _ h
    exact sub_right_inj.mp (congrArg Prod.fst h)

/-- Translate one fibre by representatives of every projected value.
This applies even to a subset B with shared input variables. -/
theorem translated_fibre (π : G →+ J) (A B : Finset G) (z : J) :
    #(A.image π) * #(fibre π B z) ≤ #(A + B) := by
  rw [← one_mul (#(A + B))]
  apply records _ _ (fun t => π t - z)
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  rw [one_mul]
  apply card_le_card_of_injOn (fun b => a + b)
  · intro b hb
    obtain ⟨hb', eq⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨add_mem_add ha hb', ?_⟩
    rw [map_add, eq, add_sub_cancel_right]
  · exact fun _ _ _ _ h => add_left_cancel h

end Images

#print axioms dense_image
#print axioms translated_fibre

/-- Bounds from the finite model for one projection of a paired output.
M is the total input exponent and d is the proposed rank. Scaling the
fibre bound by L^d avoids truncated subtraction of natural numbers. -/
structure ProbeBounds {U V W : Type*} [DecidableEq V] [DecidableEq W]
    (T : Finset U) (out : U → V) (π : V → W) (L K M d : ℕ) : Prop where
  image : #((T.image out).image π) ≤ K * L ^ d
  input : ∀ w, #(fibre (π ∘ out) T w) * L ^ d ≤ K * L ^ M
  paired : ∀ w, #(fibre π (T.image out) w) ≤ K

private lemma rank_le {U V W W' : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq W']
    {T : Finset U} {out : U → V} {π : V → W} {σ : V → W'} {L K M d e : ℕ}
    (hl : K ^ 4 < L) (ht : L ^ M ≤ K * #T)
    (hp : ProbeBounds T out π L K M d) (hs : ProbeBounds T out σ L K M e) : d ≤ e := by
  have pos : 0 < L := Nat.zero_lt_of_lt hl
  have upper : #(T.image out) ≤ K * L ^ e * K :=
    (fibre_bound σ _ _ (fun _ h => mem_image_of_mem σ h) hs.paired).trans
      (Nat.mul_le_mul_right _ hs.image)
  have count : #T * L ^ d ≤ #(T.image out) * (K * L ^ M) := by
    let A := (T.image out).image π
    have eq : #T = ∑ w ∈ A, #(fibre (π ∘ out) T w) :=
      card_eq_sum_card_fiberwise (f := π ∘ out) (fun x hx =>
        mem_image_of_mem π (mem_image_of_mem out hx))
    calc
      _ = ∑ w ∈ A, #(fibre (π ∘ out) T w) * L ^ d := by rw [← sum_mul, ← eq]
      _ ≤ ∑ _w ∈ A, K * L ^ M := sum_le_sum fun w _ => hp.input w
      _ = #A * (K * L ^ M) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ card_image_le
  have lower : L ^ d ≤ K ^ 4 * L ^ e := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := M) pos)
    calc
      _ ≤ K * #T * L ^ d := Nat.mul_le_mul_right _ ht
      _ = K * (#T * L ^ d) := mul_assoc ..
      _ ≤ K * (K * L ^ e * K * (K * L ^ M)) :=
        Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_right _ upper))
      _ = _ := by ring
  by_contra! h
  have lt := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (n := e) pos)
  rw [← pow_succ'] at lt
  exact (not_lt_of_ge ((Nat.pow_le_pow_right pos h).trans lower)) lt

/-- Two projections of the same paired image have equal rank exponents
once the scale exceeds the fourth power of the common loss. -/
theorem equal_ranks {U V W W' : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq W']
    {T : Finset U} {out : U → V} {π : V → W} {σ : V → W'} {L K M d e : ℕ}
    (hl : K ^ 4 < L) (ht : L ^ M ≤ K * #T)
    (hp : ProbeBounds T out π L K M d) (hs : ProbeBounds T out σ L K M e) : d = e :=
  Nat.le_antisymm (rank_le hl ht hp hs) (rank_le hl ht hs hp)

#print axioms equal_ranks

end
end Relay
