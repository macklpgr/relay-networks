import RelayLeaves

/-! Elimination of private quotients for every rational copy test. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)

/-- The two kinds of unweighted ranks required from a single split in Section 5. -/
def RowRanks : Prop :=
  (∀ r, finrank F (range (Q.part r)) = finrank F (range (B.part r))) ∧
  (∀ r i, finrank F (P.others Q r i) = finrank F (P.others B r i))

/-- Joint outputs of rational off-diagonal expressions, with shared inputs.
Zero expressions permit different numbers of outputs in different rows. -/
def JointRanks : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (f g : (X → V) →ₗ[F] R → Y → V),
    (∀ r o, P.Paired Q B r (fun z => f z r o) (fun z => g z r o)) →
    finrank F (range f) = finrank F (range g)

/-- The replicated rank test in the source coordinates of Section 6. -/
def CopyRanks : Prop :=
  ∀ {U O : Type} [Fintype U] [Fintype O] (C : R → I → Matrix O U ℚ),
    finrank F (range (P.copies Q C)) = finrank F (range (P.copies B C))

variable [FiniteDimensional F V] [CharZero F]

/-- Section 6, for a single arbitrary test. Only one instance of joint comparison
is used, on 2 |R| |I| |U| input vectors and |R| |O| output vectors. -/
theorem eliminate {U O : Type} [Fintype U] [Fintype O] (C : R → I → Matrix O U ℚ)
    (rows : P.RowRanks Q B)
    (joint : ∀ f g : (Slots R I U → V) →ₗ[F] R → O → V,
      (∀ r o, P.Paired Q B r (fun z => f z r o) (fun z => g z r o)) →
      finrank F (range f) = finrank F (range g)) :
    finrank F (range (P.copies Q C)) = finrank F (range (P.copies B C)) := by
  choose D hD using fun r i => inner_inverse (C r i)
  rw [P.rank_formula Q C D hD, P.rank_formula B C D hD,
    joint _ _ (fun _ o => Paired.outputs P Q B C D hD o)]
  simp only [weight, rows.1, rows.2]

theorem copyRanks_of_leafRanks (rows : P.RowRanks Q B) (joint : P.JointRanks Q B) :
    P.CopyRanks Q B := by
  intro U O _ _ C
  exact P.eliminate Q B C rows joint

#print axioms eliminate
#print axioms copyRanks_of_leafRanks

end Relay.Ports
