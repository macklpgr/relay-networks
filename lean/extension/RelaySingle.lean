import RelayElimination

/-! Recover the rank of a row, or of that row without any one source, by one copy. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)



/-- Recover the rank of a smaller map by removing uniquely determined variables.
The two-way correspondence only needs to be established on the kernels. -/
theorem nullity_aux {A E G H : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H]
    (small : A →ₗ[F] G) (large : E →ₗ[F] H) (p : E →ₗ[F] A)
    (onto : ∀ a, small a = 0 → ∃ e, large e = 0 ∧ p e = a)
    (sound : ∀ e, large e = 0 → small (p e) = 0)
    (uniq : ∀ e, large e = 0 → p e = 0 → e = 0) :
    finrank F (ker large) = finrank F (ker small) := by
  have h : range (p ∘ₗ (ker large).subtype) = ker small := by
    apply le_antisymm
    · rintro _ ⟨e, rfl⟩
      exact sound e e.property
    · intro a ha
      obtain ⟨e, he, hpe⟩ := onto a ha
      exact ⟨⟨e, he⟩, hpe⟩
  rw [← h]
  symm
  apply finrank_range_of_inj
  rw [injective_iff_map_eq_zero]
  exact fun e he => Subtype.ext (uniq e e.property he)

open scoped Classical in
def rowTest (r : R) (w : I → ℚ) (s : R) (i : I) : Matrix Unit Unit ℚ :=
  Matrix.of fun _ _ => if s = r then w i else 0

def select (w : I → ℚ) : V →ₗ[F] V := ∑ i, (w i : F) • P.part i

theorem rowTest_nullity (r : R) (w : I → ℚ) :
    finrank F (ker (P.copies Q (rowTest r w))) =
      finrank F (ker (Q.part r ∘ₗ P.select w)) := by
  classical
  have e (x : Unit → V) (s : R) (o : Unit) :
      P.copies Q (rowTest r w) x s o =
        if s = r then Q.part r (P.select w (x ())) else 0 := by
    rw [copies_apply]
    by_cases h : s = r
    · subst s
      simp [mix_apply, rowTest, select, map_sum]
    simp [mix_apply, rowTest, h]
  apply nullity_aux _ _ (proj ())
  · intro a ha
    refine ⟨fun _ => a, ?_, rfl⟩
    funext s o
    rw [e, show Q.part r (P.select w a) = 0 from ha, ite_self]
    rfl
  · intro x hx
    change Q.part r (P.select w (x ())) = 0
    simpa only [e, ite_true, Pi.zero_apply] using congrFun (congrFun hx r) ()
  · intro x _ hx
    funext u
    cases u
    exact hx

theorem select_all : P.select (fun _ => 1) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [select, total]

theorem select_except [DecidableEq I] (i : I) :
    P.select (fun j => if j = i then 0 else 1) = P.rest i := by
  apply LinearMap.ext
  intro x
  rw [rest_apply, eq_sub_iff_add_eq]
  have e : P.select (fun j => if j = i then 0 else 1) x =
      ∑ j ∈ Finset.univ.erase i, P.part j x := by
    unfold select
    rw [LinearMap.sum_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ite_true, Rat.cast_zero, LinearMap.smul_apply, zero_smul]
    rw [LinearMap.zero_apply, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [e, Finset.sum_erase_add _ _ (Finset.mem_univ i), total]

theorem rowRanks_of_copyRanks [FiniteDimensional F V] (h : P.CopyRanks Q B) : P.RowRanks Q B := by
  classical
  have a (r : R) (w : I → ℚ) :
      finrank F (range (Q.part r ∘ₗ P.select w)) =
        finrank F (range (B.part r ∘ₗ P.select w)) := by
    have b := (P.copies Q (rowTest r w)).finrank_range_add_finrank_ker
    have c := (P.copies B (rowTest r w)).finrank_range_add_finrank_ker
    rw [h, rowTest_nullity] at b
    rw [rowTest_nullity] at c
    have d := (Q.part r ∘ₗ P.select w).finrank_range_add_finrank_ker
    have e := (B.part r ∘ₗ P.select w).finrank_range_add_finrank_ker
    omega
  constructor
  · intro r
    have t := a r (fun _ => 1)
    rw [select_all, comp_id, comp_id] at t
    exact t
  · intro r i
    have t := a r (fun j => if j = i then 0 else 1)
    rw [select_except] at t
    exact t

end Relay.Ports
