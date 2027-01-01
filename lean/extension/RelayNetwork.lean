import RelayHop

/-! Exact statement of the replicated test with nonuniform port dimensions
and copy counts. Extra copies are added by zero rows and columns. -/

open Module LinearMap
noncomputable section
namespace Relay

variable {F I R : Type} [Field F] [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
  {V : I → Type} {W : R → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module F (W r)]
  (A : (∀ i, V i) ≃ₗ[F] (∀ r, W r))

variable {U : I → Type} {O : R → Type} [∀ i, Fintype (U i)]

def pad (C : ∀ r i, Matrix (O r) (U i) ℚ) (r : R) (i : I) :
    Matrix (Σ s, O s) (Σ j, U j) ℚ :=
  Matrix.of fun o u =>
    if h : o.1 = r then
      if k : u.1 = i then C r i (h ▸ o.2) (k ▸ u.2) else 0
    else 0

def widen : (∀ r, O r → W r) →ₗ[F] (∀ r, (Σ s, O s) → W r) :=
  pi fun r => pi fun o =>
    if h : o.1 = r then proj (h ▸ o.2) ∘ₗ proj r else 0

omit [Fintype R] in
theorem widen_inj : Function.Injective (widen (F := F) (W := W) (O := O)) := by
  intro x y h
  funext r o
  have a := congrFun (congrFun h r) ⟨r, o⟩
  simpa [widen] using a

theorem padded_rank (C : ∀ r i, Matrix (O r) (U i) ℚ) :
    finrank F (range ((sourcePorts F V).copies (relayPorts A) (pad C))) =
      finrank F (range (replicated A C)) := by
  rw [common_rank]
  let p : (∀ i, (Σ j, U j) → V i) →ₗ[F] (∀ i, U i → V i) :=
    pi fun i => pi fun u => proj (Sigma.mk i u) ∘ₗ proj i
  apply rank_factor _ _ p widen _ widen_inj
  · intro x
    funext r o
    obtain ⟨s, b⟩ := o
    by_cases h : s = r
    · subst s
      simp [widen]
      rw [replicated_apply, replicated_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
      · refine Finset.sum_congr rfl fun u _ => ?_
        simp [pad, p]
      · intro j hj
        simp [pad, hj]
    · rw [replicated_apply]
      simp [pad, h, widen]
  · intro x
    refine ⟨fun i a => if h : a.1 = i then x i (h ▸ a.2) else 0, ?_⟩
    funext i u
    simp [p]

variable (B : (∀ i, V i) ≃ₗ[F] (∀ r, W r))

/-- Rational copy tests between the first hop and inverse second hop. -/
def ReplicatedRanks : Prop :=
  ∀ {X : I → Type} {Y : R → Type} [∀ i, Fintype (X i)] [∀ r, Fintype (Y r)]
    (C : ∀ r i, Matrix (Y r) (X i) ℚ),
    finrank F (range (replicated A C)) = finrank F (range (replicated B C))

variable [CharZero F] [∀ i, FiniteDimensional F (V i)]

/-- Rank equality for every copied block operator is equivalent to the two
comparisons used in Section 6. Both arrays are invertible by construction. -/
theorem replicatedRanks_iff :
    ReplicatedRanks A B ↔
      (sourcePorts F V).RowRanks (relayPorts A) (relayPorts B) ∧
      (sourcePorts F V).JointRanks (relayPorts A) (relayPorts B) := by
  rw [← Ports.copyRanks_iff]
  constructor
  · intro h X Y _ _ C
    rw [common_rank, common_rank]
    exact h (X := fun _ => X) (Y := fun _ => Y) C
  · intro h X Y _ _ C
    rw [← padded_rank, ← padded_rank]
    exact h (pad C)

#print axioms replicatedRanks_iff
end Relay
