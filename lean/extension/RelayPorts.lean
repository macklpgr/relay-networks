import RelayMix

/-! The two resolutions of the identity and the private coordinates of Section 6. -/

open Module LinearMap
noncomputable section
namespace Relay

/-- Projections onto the ports in one direct sum decomposition. -/
structure Ports (F V I : Type) [Field F] [AddCommGroup V] [Module F V] [Fintype I] where
  part : I → V →ₗ[F] V
  total : ∀ x, ∑ i, part i x = x
  same : ∀ i x, part i (part i x) = part i x
  other : ∀ {i j}, i ≠ j → ∀ x, part i (part j x) = 0

namespace Ports

variable {F V I R : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q : Ports F V R)

/-- All sources except i. -/
def rest (i : I) : V →ₗ[F] V := LinearMap.id - P.part i

theorem rest_apply (i : I) (x : V) : P.rest i x = x - P.part i x := rfl

theorem part_rest (i : I) (x : V) : P.part i (P.rest i x) = 0 := by
  rw [rest_apply, map_sub, same, sub_self]

def others (r : R) (i : I) := range (Q.part r ∘ₗ P.rest i)

def quotientRow (r : R) (i : I) := (P.others Q r i).mkQ ∘ₗ Q.part r

theorem quotient_zero (r : R) (i : I) (x : V) :
    P.quotientRow Q r i x = 0 ↔ ∃ z, Q.part r (P.rest i z) = Q.part r x := by
  rw [quotientRow, comp_apply, ← mem_ker, Submodule.ker_mkQ]
  exact Iff.rfl

/-- Index size for the private contribution of i at r. -/
def weight (r : R) (i : I) :=
  finrank F (range (Q.part r)) - finrank F (P.others Q r i)

variable [FiniteDimensional F V]

theorem weight_eq (r : R) (i : I) :
    finrank F (range (P.quotientRow Q r i)) = P.weight Q r i := by
  have h := split_rank (Q.part r) (P.others Q r i).mkQ
  have hle : P.others Q r i ≤ range (Q.part r) := range_comp_le_range _ _
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hle] at h
  unfold quotientRow weight
  rw [← h, Nat.add_sub_cancel]

/-- A choice of scalar coordinates keeps the dimension visible, including dimension zero. -/
def coordEquiv (r : R) (i : I) :
    range (P.quotientRow Q r i) ≃ₗ[F] (Fin (P.weight Q r i) → F) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [weight_eq, finrank_pi, Fintype.card_fin])

def coord (r : R) (i : I) : V →ₗ[F] (Fin (P.weight Q r i) → F) :=
  (P.coordEquiv Q r i).toLinearMap ∘ₗ (P.quotientRow Q r i).rangeRestrict

theorem coord_onto (r : R) (i : I) : Function.Surjective (P.coord Q r i) :=
  (P.coordEquiv Q r i).surjective.comp (range_eq_top.mp (range_rangeRestrict _))

theorem coord_zero (r : R) (i : I) (x : V) :
    P.coord Q r i x = 0 ↔ ∃ z, Q.part r (P.rest i z) = Q.part r x := by
  rw [← quotient_zero]
  change P.coordEquiv Q r i ((P.quotientRow Q r i).rangeRestrict x) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  exact Subtype.ext_iff

@[simp] theorem coord_part (r : R) (i : I) (x : V) :
    P.coord Q r i (P.part i x) = P.coord Q r i x := by
  have h : P.coord Q r i (P.rest i x) = 0 := (coord_zero ..).mpr ⟨x, rfl⟩
  rw [rest_apply, map_sub, sub_eq_zero] at h
  exact h.symm

theorem coord_other (r : R) {i j : I} (h : i ≠ j) (x : V) :
    P.coord Q r i (P.part j x) = 0 := by
  rw [← coord_part P Q r i (P.part j x), P.other h, map_zero]

@[simp] theorem coord_row (r : R) (i : I) (x : V) :
    P.coord Q r i (Q.part r x) = P.coord Q r i x := by
  apply congrArg (P.coordEquiv Q r i)
  apply Subtype.ext
  change (P.others Q r i).mkQ (Q.part r (Q.part r x)) = _
  rw [Q.same]
  rfl

theorem coord_other_row {r s : R} (h : r ≠ s) (i : I) (x : V) :
    P.coord Q r i (Q.part s x) = 0 := by
  rw [← coord_row P Q r i (Q.part s x), Q.other h, map_zero]

/-- Private coordinates can be prescribed independently, across both indices. -/
theorem joint_onto (y : ∀ r i, Fin (P.weight Q r i) → F) :
    ∃ x, ∀ r i, P.coord Q r i x = y r i := by
  classical
  choose z hz using fun r i => P.coord_onto Q r i (y r i)
  refine ⟨∑ s, ∑ j, P.part j (Q.part s (z s j)), fun r i => ?_⟩
  rw [map_sum, Fintype.sum_eq_single r]
  · rw [map_sum, Fintype.sum_eq_single i, coord_part, coord_row, hz]
    exact fun j h => P.coord_other Q r (Ne.symm h) _
  · intro s hs
    rw [map_sum, Fintype.sum_eq_single i, coord_part,
      P.coord_other_row Q (Ne.symm hs)]
    exact fun j h => P.coord_other Q r (Ne.symm h) _

end Ports
end Relay
