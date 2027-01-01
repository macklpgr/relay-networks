import RelayProduct

/-! Independent sumsets and fibres over a projection, after a dense restriction. -/

open Finset
open scoped Pointwise Classical
noncomputable section
namespace Relay

variable {α ι G J W : Type} [AddCommGroup G] [AddCommGroup J] [AddCommGroup W]
  [DecidableEq G] [DecidableEq J] [DecidableEq W]

/-- The full difference image is controlled by the restricted sum image. -/
theorem independent_difference (f : G →+ J) (A S : Finset G) {D K : ℕ}
    (hs : S ⊆ A) (pos : S.Nonempty) (dense : #A ≤ K * #S)
    (hd : #(A - A) ≤ D * #A) :
    #(A.image f - A.image f) ≤ D ^ 3 * K * #(S.image f) := by
  have h : A.image f - A.image f ⊆ (A - A).image f := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb'', rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨a - b, sub_mem_sub ha' hb'', map_sub f a b⟩
  have big : #(A - A - A) ≤ D ^ 3 * #A := by
    have l : A - A - A ⊆ (1 : ℕ) • A - (2 : ℕ) • A := by
      rw [one_nsmul, two_nsmul]
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.mp ha
      rw [sub_sub]
      exact sub_mem_sub hy (add_mem_add hz hb)
    exact (card_le_card l).trans (growth (pos.mono hs) hd 1 2)
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr pos)
  calc
    _ ≤ #((A - A).image f) * #S := Nat.mul_le_mul_right _ (card_le_card h)
    _ ≤ #(A - A - A) * #(S.image f) := dense_image f A (A - A) S hs
    _ ≤ D ^ 3 * (K * #S) * #(S.image f) :=
      Nat.mul_le_mul_right _ (big.trans (Nat.mul_le_mul_left _ dense))
    _ = _ := by ring

/-- A small full difference set relative to the projected image controls
every fibre, including for a subset with identified variables. -/
theorem growth_fibre (π : J →+ W) (T B : Finset J) {k m n : ℕ}
    (ht : T.Nonempty) (hd : #(T - T) ≤ k * #(T.image π))
    (hb : B ⊆ m • T - n • T) (w : W) :
    #(fibre π B w) ≤ k ^ (m + 1 + n) * k := by
  have hsmall : #(T - T) ≤ k * #T := hd.trans (Nat.mul_le_mul_left _ card_image_le)
  have hsize : #T ≤ k * #(T.image π) := by
    obtain ⟨t, h⟩ := ht
    exact (card_le_card_of_injOn (fun x => x - t) (fun _ hx => sub_mem_sub hx h)
      (fun _ _ _ _ e => sub_left_inj.mp e)).trans hd
  have sub : T + B ⊆ (m + 1) • T - n • T := by
    rw [add_nsmul, one_nsmul]
    intro x hx
    obtain ⟨a, ha, b, hb', rfl⟩ := mem_add.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.mp (hb hb')
    rw [← add_sub_assoc, add_comm a y]
    exact sub_mem_sub (add_mem_add hy ha) hz
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (ht.image π))
  calc
    _ ≤ #(T + B) := translated_fibre π T B w
    _ ≤ k ^ (m + 1 + n) * #T := (card_le_card sub).trans (growth ht hsmall _ _)
    _ ≤ k ^ (m + 1 + n) * (k * #(T.image π)) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring

end Relay
