import RelayPorts

/-! Rank of the projected test. Copies are padded to a common shape. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R U O : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] [Fintype U]
  (P : Ports F V I) (Q : Ports F V R) (C : R → I → Matrix O U ℚ)

/-- Each row is embedded in V. The slot u of x contains all source components. -/
def copies : (U → V) →ₗ[F] R → O → V :=
  pi fun r => pi fun o => ∑ i, Q.part r ∘ₗ P.part i ∘ₗ proj o ∘ₗ mix F (C r i)

theorem copies_apply (x : U → V) (r : R) (o : O) :
    P.copies Q C x r o = ∑ i, Q.part r (P.part i (mix F (C r i) x o)) := by
  simp [copies]

variable [FiniteDimensional F V]

def readRow : (R → O → V) →ₗ[F] (∀ r i, Fin (P.weight Q r i) → O → F) :=
  pi fun r => pi fun i => pi fun k => pi fun o =>
    proj k ∘ₗ P.coord Q r i ∘ₗ proj o ∘ₗ proj r

theorem readRow_copies (x : U → V) (r : R) (i : I) (k : Fin (P.weight Q r i)) (o : O) :
    P.readRow Q (P.copies Q C x) r i k o =
      P.coord Q r i (mix F (C r i) x o) k := by
  classical
  change P.coord Q r i (P.copies Q C x r o) k = _
  rw [copies_apply, map_sum, Fintype.sum_eq_single i, coord_row, coord_part]
  intro j hj
  rw [coord_row, P.coord_other Q r (Ne.symm hj)]

theorem ker_readRow (x : U → V) :
    P.readRow Q (P.copies Q C x) = 0 ↔
      ∀ r i o, P.coord Q r i (mix F (C r i) x o) = 0 := by
  constructor
  · intro h r i o
    funext k
    rw [← readRow_copies, h]
    rfl
  · intro h
    funext r i k o
    rw [readRow_copies, h]
    rfl

def readInput : (U → V) →ₗ[F] (∀ r i, Fin (P.weight Q r i) → U → F) :=
  pi fun r => pi fun i => pi fun k => pi fun u =>
    proj k ∘ₗ P.coord Q r i ∘ₗ proj u

omit [Fintype U] in
theorem readInput_onto : range (P.readInput (U := U) Q) = ⊤ := by
  apply range_eq_top.mpr
  intro y
  choose x hx using fun u => P.joint_onto Q (fun r i k => y r i k u)
  exact ⟨x, funext fun r => funext fun i => funext fun k => funext fun u =>
    congrFun (hx u r i) k⟩

def privateBlocks : (∀ r i, Fin (P.weight Q r i) → U → F) →ₗ[F]
    (∀ r i, Fin (P.weight Q r i) → O → F) :=
  piMap fun r => piMap fun i => piMap fun _ => mix F (C r i)

theorem read_factor :
    P.readRow Q ∘ₗ P.copies Q C = P.privateBlocks Q C ∘ₗ P.readInput Q := by
  apply LinearMap.ext
  intro x
  funext r i k o
  change P.readRow Q (P.copies Q C x) r i k o =
    mix F (C r i) (fun u => P.coord Q r i (x u) k) o
  rw [readRow_copies]
  exact mix_map (C r i) (proj k ∘ₗ P.coord Q r i) x o

/-- The private rank is computed using the ordinary ranks of the scalar matrices over F. -/
theorem private_rank [Fintype O] :
    finrank F (range (P.readRow Q ∘ₗ P.copies Q C)) =
      ∑ r, ∑ i, P.weight Q r i * ((C r i).map (fun q => (q : F))).rank := by
  have hm (A : Matrix O U ℚ) :
      (mix F A : (U → F) →ₗ[F] O → F) = (A.map (fun q => (q : F))).mulVecLin := by
    apply LinearMap.ext
    intro x
    funext o
    rw [mix_apply]
    rfl
  rw [read_factor, range_comp_of_range_eq_top _ (readInput_onto ..)]
  rw [privateBlocks, rank_piMap]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rank_piMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rank_piMap]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    hm, Matrix.finrank_range_mulVecLin]

end Relay.Ports
