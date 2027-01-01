import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Linear algebra for the replicated tests in Sections 1 and 6. -/

open Module LinearMap
noncomputable section

namespace Relay

variable {F V W Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]

/-- Rank after applying a second map, plus the dimension lost in that step. -/
theorem split_rank [FiniteDimensional F W] (f : V →ₗ[F] W) (g : W →ₗ[F] Z) :
    finrank F (range (g ∘ₗ f)) + finrank F (range f ⊓ ker g : Submodule F W) =
      finrank F (range f) := by
  let p := range f
  let k := ker (g ∘ₗ p.subtype)
  have h := finrank_range_of_inj (f := p.subtype ∘ₗ k.subtype)
    (p.subtype_injective.comp k.subtype_injective)
  rw [range_comp, Submodule.range_subtype, show k = _ from ker_comp p.subtype g,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  rw [range_comp, h]
  have a := (g ∘ₗ p.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp] at a
  exact a

theorem rank_piMap {ι : Type} [Fintype ι] {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module F (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module F (Y i)]
    [∀ i, FiniteDimensional F (Y i)] (f : ∀ i, X i →ₗ[F] Y i) :
    finrank F (range (piMap f)) = ∑ i, finrank F (range (f i)) := by
  let g := piMap (fun i => (range (f i)).subtype)
  have inj : Function.Injective g := by
    intro x y h
    exact funext fun i => Subtype.ext (congrFun h i)
  have e : range (piMap f) = range g := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨fun i => (f i).rangeRestrict (x i), rfl⟩
    · rintro _ ⟨y, rfl⟩
      choose x hx using fun i => (y i).property
      exact ⟨x, funext hx⟩
  rw [e, finrank_range_of_inj inj, finrank_pi_fintype]

variable {U O L : Type} [Fintype U] [Fintype O]

/-- A rational inner inverse works simultaneously for all spatial dimensions. -/
theorem inner_inverse (C : Matrix O U ℚ) : ∃ D : Matrix U O ℚ, C * D * C = C := by
  classical
  let f := C.mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨Matrix.toLin'.symm g, Matrix.toLin'.injective ?_⟩
  change (C * Matrix.toLin'.symm g * C).mulVecLin = f
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
  have eg : (Matrix.toLin'.symm g).mulVecLin = g := Matrix.toLin'.apply_symm_apply g
  rw [eg]
  apply LinearMap.ext
  intro x
  have e : g (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
  change f (g (f x)) = f x
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

variable (F)

/-- Mix the copies, leaving each vector intact. -/
def mix (C : Matrix O U ℚ) : (U → V) →ₗ[F] (O → V) :=
  pi fun o => ∑ u, (C o u : F) • (proj u : (U → V) →ₗ[F] V)

omit [Fintype O] in
theorem mix_apply (C : Matrix O U ℚ) (x : U → V) (o : O) :
    mix F C x o = ∑ u, (C o u : F) • x u := by
  simp [mix]

theorem mix_mul [CharZero F] (B : Matrix L O ℚ) (C : Matrix O U ℚ) (x : U → V) :
    mix F (B * C) x = mix F B (mix F C x) := by
  funext l
  simp only [mix_apply, Matrix.mul_apply, Rat.cast_sum, Finset.sum_smul,
    Rat.cast_mul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

theorem mix_inner [CharZero F] {C : Matrix O U ℚ} {D : Matrix U O ℚ} (h : C * D * C = C)
    (x : U → V) : mix F C (mix F D (mix F C x)) = mix F C x := by
  rw [← mix_mul, ← mix_mul, h]

variable {F}

omit [Fintype O] in
theorem mix_map (C : Matrix O U ℚ) (f : V →ₗ[F] W) (x : U → V) (o : O) :
    f (mix F C x o) = mix F C (fun u => f (x u)) o := by
  simp only [mix_apply, map_sum, map_smul]

end Relay
