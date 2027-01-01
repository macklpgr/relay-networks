import RelayCounts
import RelayNetwork

/-! A finite interface for applying the counting argument to the linear maps themselves.
The time index is arbitrary and can vary from one rank test to the next. -/

open Module LinearMap Finset
open scoped Pointwise Classical
noncomputable section
namespace Relay

variable {F V I R τ X Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)

abbrev Words (τ V : Type) := (τ → V) × (τ → V)

def onWords (f g : V →ₗ[F] V) (x : Words τ V) : Words τ V :=
  (fun t => f (x.1 t), fun t => g (x.2 t))

def jointOutput (f g : (X → V) →ₗ[F] R → Y → V) (x : X → Words τ V) :
    Words τ (R → Y → V) :=
  (fun t => f (fun a => (x a).1 t), fun t => g (fun a => (x a).2 t))

/-- Index of one permitted leaf, including its output row. -/
structure Leaf (I R : Type) where
  r : R
  i : I
  s : R
  j : I
  off : r ≠ s

def leafMap (l : Leaf I R) := P.branch Q l.r l.i l.s ∘ₗ P.part l.j

def pairedLeaf (l : Leaf I R) : Words τ V → Words τ V :=
  onWords (leafMap P Q l) (leafMap P B l)

/-- Fixed-test hypotheses. Slots may repeat a leaf, e.g. in separate copies of
the same row. T contains tuples of centred words so constants can be removed. -/
def JointModel (f g : (X → V) →ₗ[F] R → Y → V) : Prop :=
  ∃ (τ ι : Type) (_ : Fintype τ) (_ : Fintype ι) (l : ι → Leaf I R)
    (E : Finset (Words τ V)) (N H : ι → ℕ) (K : ℕ → ℕ),
    Extraction E (fun i => pairedLeaf P Q B (l i)) N H K ∧
    ∀ Z ⊆ E, #E ≤ wordLoss K (Fintype.card ι) * #Z →
      ∃ (z : Words τ V) (_ : z ∈ Z) (T : Finset (X → Words τ V)),
        (∀ x ∈ T, ∀ a, x a + z ∈ Z) ∧
        Nonempty (Comparison Z (fun i => pairedLeaf P Q B (l i)) N H
          (diffLoss K (Fintype.card ι)) T (jointOutput f g)
          (AddMonoidHom.fst _ _) (AddMonoidHom.snd _ _)
          (finrank F (range f)) (finrank F (range g)))

theorem JointModel.rank {f g : (X → V) →ₗ[F] R → Y → V}
    (model : JointModel P Q B f g) :
    finrank F (range f) = finrank F (range g) := by
  obtain ⟨τ, ι, ft, fi, l, E, N, H, K, data, after⟩ := model
  obtain ⟨Z, hz, large, compare⟩ :=
    data.select (U := X → Words τ V) (J := Words τ (R → Y → V)) (W := τ → R → Y → V)
  obtain ⟨_, _, T, _, ⟨c⟩⟩ := after Z hz large
  exact compare T _ _ _ _ _ c

end Relay
