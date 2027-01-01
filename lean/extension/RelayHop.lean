import RelayCriterion

/-! Passage to the actual block operators. The input of the second array is
the inverse second hop B, with the same direction as the first hop. -/

open Module LinearMap
noncomputable section
namespace Relay

variable {F I R : Type} [Field F] [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
  {V : I → Type} {W : R → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module F (W r)]
  (A : (∀ i, V i) ≃ₗ[F] (∀ r, W r))

def sourcePorts (F : Type) [Field F] (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] : Ports F (∀ i, V i) I where
  part i := single F V i ∘ₗ proj i
  total x := LinearMap.sum_single_apply V x
  same i x := by simp
  other := by
    intro i j h x
    change single F V i ((Pi.single j (x j) : ∀ i, V i) i) = 0
    rw [Pi.single_eq_of_ne h, map_zero]

def embedRow (r : R) := A.symm.toLinearMap ∘ₗ single F W r

omit [Fintype I] [Fintype R] [DecidableEq I] in
theorem embedRow_inj (r : R) : Function.Injective (embedRow A r) := by
  intro x y h
  have e : (Pi.single r x : ∀ s, W s) = Pi.single r y := A.symm.injective h
  simpa using congrFun e r

def relayPorts : Ports F (∀ i, V i) R where
  part r := embedRow A r ∘ₗ proj r ∘ₗ A.toLinearMap
  total x := by
    change ∑ r, A.symm (Pi.single r (A x r)) = x
    rw [← map_sum, LinearMap.sum_single_apply, LinearEquiv.symm_apply_apply]
  same r x := by simp [embedRow]
  other := by
    intro r s h x
    change embedRow A r (A (A.symm (Pi.single s (A x s))) r) = 0
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne h, map_zero]

def link (r : R) (i : I) : V i →ₗ[F] W r :=
  proj r ∘ₗ A.toLinearMap ∘ₗ single F V i

/-- Equation (1), with potentially different finite index types at every port. -/
def replicated {U : I → Type} {O : R → Type} [∀ i, Fintype (U i)]
    (C : ∀ r i, Matrix (O r) (U i) ℚ) :
    (∀ i, U i → V i) →ₗ[F] (∀ r, O r → W r) :=
  pi fun r => pi fun o => ∑ i, link A r i ∘ₗ proj o ∘ₗ mix F (C r i) ∘ₗ proj i

omit [Fintype R] [DecidableEq R] in
theorem replicated_apply {U : I → Type} {O : R → Type} [∀ i, Fintype (U i)]
    (C : ∀ r i, Matrix (O r) (U i) ℚ) (x : ∀ i, U i → V i) (r : R) (o : O r) :
    replicated A C x r o = ∑ i, ∑ u, (C r i o u : F) • link A r i (x i u) := by
  simp [replicated, mix_apply]

theorem rank_factor {X Y X' Y' : Type} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup X'] [Module F X']
    [AddCommGroup Y'] [Module F Y'] (f : X →ₗ[F] Y) (g : X' →ₗ[F] Y')
    (p : X' →ₗ[F] X) (j : Y →ₗ[F] Y') (hp : Function.Surjective p)
    (hj : Function.Injective j) (e : ∀ x, g x = j (f (p x))) :
    finrank F (range g) = finrank F (range f) := by
  have h := finrank_range_of_inj (f := j ∘ₗ (range f).subtype)
    (hj.comp (range f).subtype_injective)
  rw [range_comp, Submodule.range_subtype] at h
  rw [show g = j ∘ₗ (f ∘ₗ p) from LinearMap.ext e, range_comp,
    range_comp_of_range_eq_top _ (range_eq_top.mpr hp), h]

theorem common_rank {U O : Type} [Fintype U] (C : R → I → Matrix O U ℚ) :
    finrank F (range ((sourcePorts F V).copies (relayPorts A) C)) =
      finrank F (range (replicated A (U := fun _ => U) (O := fun _ => O) C)) := by
  let p : (U → ∀ i, V i) →ₗ[F] (∀ i, U → V i) :=
    pi fun i => pi fun u => proj i ∘ₗ proj u
  let j : (∀ r, O → W r) →ₗ[F] R → O → (∀ i, V i) :=
    pi fun r => pi fun o => embedRow A r ∘ₗ proj o ∘ₗ proj r
  apply rank_factor _ _ p j
  · exact fun x => ⟨fun u i => x i u, rfl⟩
  · intro x y h
    exact funext fun r => funext fun o => embedRow_inj A r (congrFun (congrFun h r) o)
  intro x
  funext r o
  change _ = embedRow A r (replicated A C (p x) r o)
  rw [Ports.copies_apply, replicated_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mix_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul, map_smul]
  rfl

end Relay
