import RelayCopies

/-! A parametrization of the residual image without any choice of kernel bases.
For each link, use the two sets of slots marked false and true respectively.
The latter pass through I - DC for a rational inner inverse D of C. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R U O : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] [Fintype U]
  (P : Ports F V I) (Q : Ports F V R) (C : R → I → Matrix O U ℚ)
  (D : R → I → Matrix U O ℚ) [Fintype O]

abbrev Slots (R I U : Type) := R × I × Bool × U

def batch (s : R) (i : I) (b : Bool) : (Slots R I U → V) →ₗ[F] (U → V) :=
  pi fun u => proj (s, i, b, u)

def feed (s : R) (i : I) : (Slots R I U → V) →ₗ[F] (U → V) :=
  piMap (fun _ => P.rest i) ∘ₗ batch s i false +
    (batch s i true - mix F (D s i) ∘ₗ mix F (C s i) ∘ₗ batch s i true)

omit [Fintype R] in
theorem feed_apply (z : Slots R I U → V) (s : R) (i : I) (u : U) :
    P.feed C D s i z u = P.rest i (z (s, i, false, u)) +
      (z (s, i, true, u) - mix F (D s i) (mix F (C s i) (batch (F := F) s i true z)) u) := rfl

def generate : (Slots R I U → V) →ₗ[F] (U → V) :=
  pi fun u => ∑ i, ∑ s, P.part i ∘ₗ Q.part s ∘ₗ proj u ∘ₗ P.feed C D s i

theorem generate_apply (z : Slots R I U → V) (u : U) :
    P.generate Q C D z u = ∑ i, ∑ s, P.part i (Q.part s (P.feed C D s i z u)) := by
  simp [generate]

theorem generate_part (z : Slots R I U → V) (i : I) (u : U) :
    P.part i (P.generate Q C D z u) = ∑ s, P.part i (Q.part s (P.feed C D s i z u)) := by
  classical
  rw [generate_apply, map_sum, Fintype.sum_eq_single i]
  · simp only [map_sum, same]
  intro j h
  simp only [map_sum, P.other (Ne.symm h), Finset.sum_const_zero]

def residual := P.copies Q C ∘ₗ P.generate Q C D

variable [FiniteDimensional F V]

theorem generate_coord (z : Slots R I U → V) (r : R) (i : I) (u : U) :
    P.coord Q r i (P.generate Q C D z u) = P.coord Q r i
      (z (r, i, true, u) - mix F (D r i) (mix F (C r i) (batch (F := F) r i true z)) u) := by
  classical
  rw [← coord_part P Q r i, generate_part, map_sum, Fintype.sum_eq_single r]
  · rw [coord_part, coord_row, feed_apply, map_add, rest_apply, map_sub,
      coord_part, sub_self, zero_add]
  intro s h
  rw [coord_part, P.coord_other_row Q (Ne.symm h)]

variable [CharZero F]
  (hD : ∀ r i, C r i * D r i * C r i = C r i)

include hD in
theorem generate_in_ker (z : Slots R I U → V) :
    P.readRow Q (P.copies Q C (P.generate Q C D z)) = 0 := by
  apply (ker_readRow ..).mpr
  intro r i o
  let y : U → V := batch (F := F) r i true z
  let w := y - mix F (D r i) (mix F (C r i) y)
  have hw : mix F (C r i) w = 0 := by
    unfold w
    rw [map_sub, mix_inner F (hD r i), sub_self]
  rw [mix_map]
  have e : (fun u => P.coord Q r i (P.generate Q C D z u)) =
      fun u => P.coord Q r i (w u) := funext (P.generate_coord Q C D z r i)
  rw [e, ← mix_map, hw, Pi.zero_apply, map_zero]

omit [CharZero F] in
/-- Lift a residual input. On row s the DC contribution can be supplied
by the other sources, so it is covered by the first family of generators. -/
theorem generate_surj (x : U → V) (h : P.readRow Q (P.copies Q C x) = 0) :
    ∃ z, P.generate Q C D z = x := by
  have hq (r : R) (i : I) (u : U) :
      P.coord Q r i (mix F (D r i) (mix F (C r i) x) u) = 0 := by
    rw [mix_map, show (fun o => P.coord Q r i (mix F (C r i) x o)) = 0 from
      funext ((P.ker_readRow Q C x).mp h r i), map_zero, Pi.zero_apply]
  choose a ha using fun r i u => (P.coord_zero Q r i _).mp (hq r i u)
  let z : Slots R I U → V := fun ⟨s, i, b, u⟩ => if b then x u else a s i u
  have row (s : R) (i : I) (u : U) : Q.part s (P.feed C D s i z u) = Q.part s (x u) := by
    rw [feed_apply, map_add, map_sub]
    change Q.part s (P.rest i (a s i u)) + (Q.part s (x u) -
      Q.part s (mix F (D s i) (mix F (C s i) x) u)) = _
    rw [ha, add_comm, sub_add_cancel]
  refine ⟨z, ?_⟩
  funext u
  rw [generate_apply]
  simp only [row, ← map_sum, Q.total, P.total]

include hD in
theorem residual_image :
    range (P.residual Q C D) = range (P.copies Q C) ⊓ ker (P.readRow Q) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨P.generate Q C D z, rfl⟩, P.generate_in_ker Q C D hD z⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨z, rfl⟩ := P.generate_surj Q C D x hx
    exact ⟨z, rfl⟩

include hD in
theorem rank_formula :
    finrank F (range (P.copies Q C)) =
      (∑ r, ∑ i, P.weight Q r i * ((C r i).map (fun q => (q : F))).rank) +
        finrank F (range (P.residual Q C D)) := by
  rw [← P.private_rank Q C, P.residual_image Q C D hD]
  exact (split_rank _ _).symm

#print axioms rank_formula
end Relay.Ports
