import Relay
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Fintype.BigOperators

/-! Simultaneous extraction on original words, and growth after extraction. -/

open Finset
open scoped Pointwise Classical NNRat
noncomputable section
namespace Relay

variable {α G ι : Type} [AddCommGroup G] [DecidableEq G]

/-- The unselected data for a leaf on the current word set X.
The complementary tuples and quotient/probe spaces may change at each step. -/
def Available (X : Finset α) (f : α → G) (N F K : ℕ) : Prop :=
  ∃ (β γ δ : Type) (Y : Finset β) (g : β → G) (Q : Finset G) (q : G → γ)
    (p : G → δ) (H D : ℕ),
    0 < N ∧ 0 < F * H ∧ Y.Nonempty ∧
    (∀ x ∈ X, ∀ y ∈ Y, q (f x + g y) = q (g y)) ∧
    #(Q.image p) * D ≤ N ∧
    (∀ i z, #(fibre p (fibre q Q i) z) ≤ D) ∧
    (∀ a, #(fibre f X a) ≤ F) ∧ (∀ b, #(fibre g Y b) ≤ H) ∧
    #(Y.image (q ∘ g)) * (N ^ 2 * (F * H)) ≤ K * (#X * #Y) ∧
    #X * #Y ≤ K * edges (fun x y => f x + g y ∈ Q) X Y

/-- Recorded losses include earlier rounds so no monotonicity of the budgets is needed. -/
def wordLoss (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => wordLoss K t + 4 * (2 * K t ^ 4) ^ 2 * (2 * K t ^ 4)

def diffLoss (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => diffLoss K t + 4 * (2 * K t ^ 4) ^ 2 * (512 * (2 * K t ^ 4) ^ 6) ^ 2

private theorem extractRound {X : Finset α} {f : α → G} {N F K : ℕ}
    (hx : X.Nonempty) (a : Available X f N F K) :
    ∃ Z ⊆ X, N * F ≤ 4 * (2 * K ^ 4) ^ 2 * (2 * K ^ 4) * #Z ∧
      #(Z.image f) ≤ N ∧
      #(Z.image f - Z.image f) ≤ 4 * (2 * K ^ 4) ^ 2 * (512 * (2 * K ^ 4) ^ 6) ^ 2 * N := by
  obtain ⟨β, γ, δ, Y, g, Q, q, p, H, D, hn, hfh, hy, hq, hp, hdp, hf, hg, hc, he⟩ := a
  let R := fun x y => f x + g y ∈ Q
  have pos : 0 < edges R X Y :=
    Nat.pos_of_mul_pos_left ((Nat.mul_pos (card_pos.mpr hx) (card_pos.mpr hy)).trans_le he)
  have hd : (#X * #Y) ^ 2 * (#(Y.image (q ∘ g)) * (N ^ 2 * (F * H))) ≤
      K ^ 4 * edges R X Y ^ 3 := by
    calc
      _ ≤ (#X * #Y) ^ 2 * (K * (#X * #Y)) := Nat.mul_le_mul_left _ hc
      _ = K * (#X * #Y) ^ 3 := by ring
      _ ≤ K * (K * edges R X Y) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
      _ = _ := by ring
  obtain ⟨Z, hz, hsize, _, htop, hdiff⟩ := leaf_from_probes X Y R f g Q q p hn hfh
    pos (fun _ _ _ _ h => h) hq hp hdp hf hg hd
  exact ⟨Z, hz, hsize, htop, hdiff⟩

variable (E : Finset α) (f : ι → α → G) (N F : ι → ℕ) (K : ℕ → ℕ)

/-- Extract one word set for all leaves. Each graph only has to be available
at the corresponding earlier density, without a common choice of graph. -/
theorem simultaneous (S : Finset ι) (he : E.Nonempty)
    (size : ∀ i ∈ S, #E ≤ N i * F i)
    (probe : ∀ t < #S, ∀ X ⊆ E, #E ≤ wordLoss K t * #X →
      ∀ i ∈ S, Available X (f i) (N i) (F i) (K t)) :
    ∃ Z ⊆ E, #E ≤ wordLoss K #S * #Z ∧ ∀ i ∈ S,
      #(Z.image (f i)) ≤ N i ∧
      #(Z.image (f i) - Z.image (f i)) ≤ diffLoss K #S * N i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨E, Subset.rfl, by simp [wordLoss], by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at probe ⊢
    have sub : S ⊆ insert i S := subset_insert ..
    obtain ⟨X, hx, large, good⟩ := ih (fun j hj => size j (sub hj))
      fun t ht Y hy hy' j hj => probe t (Nat.lt_succ_of_lt ht) Y hy hy' j (sub hj)
    have mem := mem_insert_self i S
    have non : X.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
      ((card_pos.mpr he).trans_le large))
    obtain ⟨Z, hz, hsize, htop, hd⟩ := extractRound non
      (probe #S (Nat.lt_succ_self _) X hx large i mem)
    refine ⟨Z, hz.trans hx, (size i mem).trans (hsize.trans ?_), ?_⟩
    · rw [wordLoss]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    intro j hj
    rw [diffLoss]
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨htop, hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩
    have sm := image_mono (f j) hz
    exact ⟨(card_le_card sm).trans (good j hj).1,
      (card_le_card (sub_subset_sub sm sm)).trans ((good j hj).2.trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))⟩

/-- Natural-number form of Plünnecke–Ruzsa, including zero summands. -/
theorem growth {A : Finset G} {k : ℕ} (a : A.Nonempty) (h : #(A - A) ≤ k * #A)
    (m n : ℕ) : #(m • A - n • A) ≤ k ^ (m + n) * #A := by
  have pos : (0 : ℚ≥0) < #A := by exact_mod_cast card_pos.mpr a
  have ratio : (#(A - A) / #A : ℚ≥0) ≤ k := by
    apply (div_le_iff₀ pos).mpr
    exact_mod_cast h
  have b : (#(m • A - n • A) : ℚ≥0) ≤ (k : ℚ≥0) ^ (m + n) * #A := by
    refine (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub a A m n).trans ?_
    gcongr
  exact_mod_cast b

#print axioms simultaneous
#print axioms growth
end Relay
