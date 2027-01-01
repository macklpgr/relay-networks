import RelayExpansion

/-! A two-way algebraic characterization of the copied rank condition. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)

variable [FiniteDimensional F V] [CharZero F]

theorem jointRanks_of_copyRanks (h : P.CopyRanks Q B) : P.JointRanks Q B := by
  intro X Y _ _ f g pair
  choose c hc hc' using fun r y => Paired.coefficients P Q B (pair r y)
  have a := (P.copies Q (expand c)).finrank_range_add_finrank_ker
  have b := (P.copies B (expand c)).finrank_range_add_finrank_ker
  rw [h, P.expanded_nullity Q c f hc] at a
  rw [P.expanded_nullity B c g hc'] at b
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  omega

/-- The two rank comparisons used from Section 5 are together equivalent to
the replicated test, for arbitrary finite decompositions of the common space. -/
theorem copyRanks_iff :
    P.CopyRanks Q B ↔ P.RowRanks Q B ∧ P.JointRanks Q B :=
  ⟨fun h => ⟨P.rowRanks_of_copyRanks Q B h, P.jointRanks_of_copyRanks Q B h⟩,
    fun h => P.copyRanks_of_leafRanks Q B h.1 h.2⟩

#print axioms copyRanks_iff
end Relay.Ports
