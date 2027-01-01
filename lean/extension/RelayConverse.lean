import RelayModels

/-! The one-split counting input and the resulting conditional converse. -/

open Module LinearMap Finset
open scoped Pointwise Classical
noncomputable section
namespace Relay

variable {F V I R τ X Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)

/-- A partial row on a dense set of original inputs lies in a translate of
a paired row set. Only the latter set needs fibre estimates. -/
structure RowSlice (T : Finset (Words τ V)) (f g : V →ₗ[F] V) where
  row : Finset (Words τ V)
  shift : Words τ V
  L : ℕ
  M : ℕ
  K : ℕ
  scale : K ^ 4 < L
  many : L ^ M ≤ K * #T
  inside : ∀ x ∈ T, onWords f g x + shift ∈ row
  left : ∀ z, #(fibre Prod.fst row z) ≤ K
  right : ∀ z, #(fibre Prod.snd row z) ≤ K
  image_left : #((T.image (onWords f g)).image Prod.fst) ≤ K * L ^ finrank F (range f)
  image_right : #((T.image (onWords f g)).image Prod.snd) ≤ K * L ^ finrank F (range g)
  input_left : ∀ z, #(fibre (Prod.fst ∘ onWords f g) T z) * L ^ finrank F (range f) ≤ K * L ^ M
  input_right : ∀ z, #(fibre (Prod.snd ∘ onWords f g) T z) * L ^ finrank F (range g) ≤ K * L ^ M

theorem RowSlice.rank {T : Finset (Words τ V)} {f g : V →ₗ[F] V} (a : RowSlice T f g) :
    finrank F (range f) = finrank F (range g) := by
  have cap (p : Words τ V →+ (τ → V)) (hp : ∀ z, #(fibre p a.row z) ≤ a.K) (z : τ → V) :
      #(fibre p (T.image (onWords f g)) z) ≤ a.K := by
    refine (card_le_card_of_injOn (fun w => w + a.shift) ?_
      (fun _ _ _ _ h => add_right_cancel h)).trans (hp (z + p a.shift))
    intro w hw
    obtain ⟨h, e⟩ := mem_filter.mp hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨a.inside x hx, by rw [map_add, e]⟩
  exact equal_ranks a.scale a.many
    (show ProbeBounds T (onWords f g) Prod.fst a.L a.K a.M (finrank F (range f)) from
      ⟨a.image_left, a.input_left, cap (AddMonoidHom.fst _ _) a.left⟩)
    (show ProbeBounds T (onWords f g) Prod.snd a.L a.K a.M (finrank F (range g)) from
      ⟨a.image_right, a.input_right, cap (AddMonoidHom.snd _ _) a.right⟩)

def RowModel (f g : V →ₗ[F] V) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (T : Finset (Words τ V)), Nonempty (RowSlice T f g)

theorem RowModel.rank {f g : V →ₗ[F] V} (h : RowModel f g) :
    finrank F (range f) = finrank F (range g) := by
  obtain ⟨_, _, _, ⟨a⟩⟩ := h
  exact a.rank

/-- Finite inputs to the converse. The models may vary with the test. -/
structure Counts : Prop where
  complementary : ∀ r i, RowModel (Q.part r ∘ₗ P.rest i) (B.part r ∘ₗ P.rest i)
  joint : ∀ {X Y : Type} [Fintype X] [Fintype Y] (f g : (X → V) →ₗ[F] R → Y → V),
    (∀ r o, P.Paired Q B r (fun x => f x r o) (fun x => g x r o)) → JointModel P Q B f g

end Relay

open Module LinearMap
noncomputable section
namespace Relay

variable {F I R : Type} [Field F] [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
  {V : I → Type} {W : R → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module F (W r)]
  (A : (∀ i, V i) ≃ₗ[F] (∀ r, W r))
  (B : (∀ i, V i) ≃ₗ[F] (∀ r, W r))

omit [DecidableEq I] [Fintype I] in
theorem fullRow_rank (r : R) :
    finrank F (range ((relayPorts A).part r)) = finrank F (W r) := by
  have e : range ((relayPorts A).part r) = range (embedRow A r) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨A x r, rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨embedRow A r x, ?_⟩
      simp [relayPorts, embedRow]
  rw [e, finrank_range_of_inj (embedRow_inj A r)]

/-- From finite graph and probe bounds to the full rational rank criterion.
No equality of ranks is required in Counts. -/
theorem replicatedRanks_of_counts [CharZero F] [∀ i, FiniteDimensional F (V i)]
    (h : Counts (sourcePorts F V) (relayPorts A) (relayPorts B)) :
    ReplicatedRanks A B := by
  apply (replicatedRanks_iff A B).mpr
  refine ⟨⟨fun r => (fullRow_rank A r).trans (fullRow_rank B r).symm,
    fun r i => (h.complementary r i).rank⟩, ?_⟩
  intro X Y _ _ f g pair
  exact JointModel.rank _ _ _ (h.joint f g pair)

#print axioms replicatedRanks_of_counts
end Relay
