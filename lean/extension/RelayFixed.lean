import RelayConverse

/-! Local form for testing one prescribed collection of weights. -/

open Module LinearMap
noncomputable section
namespace Relay

variable {F I R : Type} [Field F] [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
  {V : I → Type} {W : R → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module F (W r)]
  (A : (∀ i, V i) ≃ₗ[F] (∀ r, W r))
  (B : (∀ i, V i) ≃ₗ[F] (∀ r, W r))
  [CharZero F] [∀ i, FiniteDimensional F (V i)]

/-- For one prescribed test the only joint counting model needed is for the
single explicit residual pair. The auxiliary rational matrices can always
be chosen by applying inner_inverse to each padded link matrix. -/
theorem fixed_rank_of_counts {U : I → Type} {O : R → Type}
    [∀ i, Fintype (U i)] [∀ r, Fintype (O r)]
    (C : ∀ r i, Matrix (O r) (U i) ℚ)
    (D : R → I → Matrix (Σ i, U i) (Σ r, O r) ℚ)
    (hD : ∀ r i, pad C r i * D r i * pad C r i = pad C r i)
    (rows : ∀ r i, RowModel ((relayPorts A).part r ∘ₗ (sourcePorts F V).rest i)
        ((relayPorts B).part r ∘ₗ (sourcePorts F V).rest i))
    (joint : JointModel (sourcePorts F V) (relayPorts A) (relayPorts B)
      ((sourcePorts F V).residual (relayPorts A) (pad C) D)
      ((sourcePorts F V).residual (relayPorts B) (pad C) D)) :
    finrank F (range (replicated A C)) = finrank F (range (replicated B C)) := by
  have h : (sourcePorts F V).RowRanks (relayPorts A) (relayPorts B) :=
    ⟨fun r => (fullRow_rank A r).trans (fullRow_rank B r).symm, fun r i => (rows r i).rank⟩
  rw [← padded_rank, ← padded_rank,
    Ports.rank_formula _ (relayPorts A) _ D hD,
    Ports.rank_formula _ (relayPorts B) _ D hD,
    JointModel.rank _ _ _ joint]
  simp only [Ports.weight, h.1, h.2]

#print axioms fixed_rank_of_counts
end Relay
