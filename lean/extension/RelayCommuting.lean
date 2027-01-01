import RelayNetwork

/-! An exact special case. If the first decomposition commutes with the
source decomposition, no replicated tests are needed on the second array. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)

/-- A source projection preserves each relay summand. -/
def Compatible : Prop :=
  ∀ i r x, P.part i (Q.part r x) = Q.part r (P.part i x)

theorem Compatible.vanish (h : P.Compatible Q) (i : I) {r s : R} (ne : r ≠ s) (x : V) :
    P.branch Q r i s x = 0 := by
  change Q.part r (P.part i (Q.part s x)) = 0
  rw [h i s, Q.other ne]

theorem Paired.trivial {r : R} {f g : (Z → V) → V} (expr : P.Paired Q B r f g)
    (a : P.Compatible Q) (b : P.Compatible B) (x : Z → V) :
    f x = 0 ∧ g x = 0 := by
  induction expr with
  | leaf i s j z h => exact ⟨a.vanish P Q i h _, b.vanish P B i h _⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ ih ik => simp [ih, ik]
  | sub _ _ ih ik => simp [ih, ik]
  | scale _ _ ih => simp [ih]

theorem compatible_joint (a : P.Compatible Q) (b : P.Compatible B) : P.JointRanks Q B := by
  intro X Y _ _ f g h
  have e : f = g := by
    apply LinearMap.ext
    intro x
    funext r o
    obtain ⟨u,v⟩ := Paired.trivial P Q B (h r o) a b x
    exact u.trans v.symm
  rw [e]

theorem compatible_of_joint [FiniteDimensional F V] (a : P.Compatible Q)
    (h : P.JointRanks Q B) : P.Compatible B := by
  classical
  have off (i : I) (r s : R) (ne : r ≠ s) (x : V) : P.branch B r i s x = 0 := by
    let test (D : Ports F V R) : (Unit → V) →ₗ[F] R → Unit → V :=
      pi fun t => pi fun _ => if t = r then P.branch D t i s ∘ₗ proj () else 0
    have hh := h (test Q) (test B) (by
      intro t o
      by_cases e : t = r
      · subst t
        simp [test]
        exact Paired.full P Q B i s () ne
      · simp [test, e]
        exact Paired.zero)
    have z : test Q = 0 := by
      apply LinearMap.ext
      intro y
      funext t o
      by_cases e : t = r
      · subst t
        simpa [test] using Compatible.vanish P Q a i ne (y ())
      simp [test, e]
    rw [z, range_zero, finrank_bot] at hh
    have low : range (test B) = ⊥ := Submodule.finrank_eq_zero.mp hh.symm
    have v := mem_range_self (test B) (fun _ => x)
    rw [low, Submodule.mem_bot] at v
    simpa [test] using congrFun (congrFun v r) ()
  intro i r x
  calc
    P.part i (B.part r x) = B.part r (P.part i (B.part r x)) := by
      conv_lhs => rw [← B.total (P.part i (B.part r x))]
      rw [Fintype.sum_eq_single r]
      exact fun s hs => off i s r hs x
    _ = B.part r (P.part i x) := by
      conv_rhs => rw [← B.total x, map_sum, map_sum]
      rw [Fintype.sum_eq_single r]
      exact fun s hs => off i r s (Ne.symm hs) x

end Relay.Ports

open Module LinearMap
noncomputable section
namespace Relay

variable {F I R : Type} [Field F] [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
  {V : I → Type} {W : R → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module F (W r)]
  (A : (∀ i, V i) ≃ₗ[F] (∀ r, W r))
  (B : (∀ i, V i) ≃ₗ[F] (∀ r, W r))

/-- When the first array preserves the common decomposition, a finite set
of projection identities and complementary row ranks decides all copies. -/
theorem replicatedRanks_iff_compatible [CharZero F] [∀ i, FiniteDimensional F (V i)]
    (a : (sourcePorts F V).Compatible (relayPorts A)) :
    ReplicatedRanks A B ↔
      (sourcePorts F V).Compatible (relayPorts B) ∧
      (sourcePorts F V).RowRanks (relayPorts A) (relayPorts B) := by
  rw [replicatedRanks_iff]
  exact ⟨fun h => ⟨Ports.compatible_of_joint _ _ _ a h.2, h.1⟩,
    fun h => ⟨h.2, Ports.compatible_joint _ _ _ a h.1⟩⟩

#print axioms replicatedRanks_iff_compatible
end Relay
