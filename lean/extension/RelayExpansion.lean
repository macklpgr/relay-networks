import RelayCoefficients

/-! One copy test for a whole family of joint outputs. Each auxiliary copy
is constrained in all rows, including the rows where it must vanish. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)
variable {Y : Type} [Fintype Z]
  (c : R → Y → I → Aux R I Z → ℚ)

open scoped Classical in
def expand (r : R) (i : I) : Matrix (Y ⊕ Aux R I Z) (Z ⊕ Aux R I Z) ℚ :=
  Matrix.of fun o u =>
    match o, u with
    | .inl _, .inl _ => 0
    | .inl y, .inr a => c r y i a
    | .inr a, .inl z => if (r, i, z) = a then -1 else 0
    | .inr a, .inr b => if b = a then 1 else 0

theorem expanded_left (x : Z ⊕ Aux R I Z → V) (r : R) (y : Y) :
    P.copies Q (expand c) x r (.inl y) =
      ∑ i, Q.part r (P.part i (∑ a, (c r y i a : F) • x (.inr a))) := by
  simp only [copies_apply, mix_apply, Fintype.sum_sum_type]
  simp [expand]

theorem expanded_mix (x : Z ⊕ Aux R I Z → V) (r : R) (i : I) (a : Aux R I Z)
    [DecidableEq R] [DecidableEq I] :
    mix F (expand c r i) x (.inr a) =
      x (.inr a) - if r = a.1 ∧ i = a.2.1 then x (.inl a.2.2) else 0 := by
  classical
  obtain ⟨s, j, z⟩ := a
  rw [mix_apply, Fintype.sum_sum_type,
    Fintype.sum_eq_single z, Fintype.sum_eq_single (s, j, z)]
  · by_cases h : r = s ∧ i = j
    · simp [expand, h, sub_eq_neg_add]
    simp [expand, h]
  · intro b hb
    simp [expand, hb]
  · intro w hw
    simp [expand, hw]

theorem expanded_right (x : Z ⊕ Aux R I Z → V) (r : R) (a : Aux R I Z) :
    P.copies Q (expand c) x r (.inr a) =
      Q.part r (x (.inr a) - P.middle Q (x ∘ Sum.inl) a) := by
  classical
  rw [copies_apply]
  simp only [expanded_mix, map_sub, Finset.sum_sub_distrib]
  rw [← map_sum, P.total, Fintype.sum_eq_single a.2.1]
  · by_cases h : r = a.1
    · rw [middle, h, Q.same]
      simp
    simp [middle, h, Q.other h]
  · intro i hi
    simp [hi]

theorem force_middle (x : Z ⊕ Aux R I Z → V) (h : P.copies Q (expand c) x = 0) :
    ∀ a, x (.inr a) = P.middle Q (x ∘ Sum.inl) a := by
  intro a
  apply sub_eq_zero.mp
  rw [← Q.total (x (.inr a) - P.middle Q (x ∘ Sum.inl) a)]
  exact Finset.sum_eq_zero fun r _ => by rw [← expanded_right P Q c, h]; rfl

theorem expanded_nullity (f : (Z → V) →ₗ[F] R → Y → V)
    (hf : ∀ r y x, P.evaluate Q r (c r y) x = f x r y) :
    finrank F (ker (P.copies Q (expand c))) = finrank F (ker f) := by
  apply nullity_aux _ _ (pi fun z => proj (.inl z))
  · intro x hx
    refine ⟨Sum.elim x (P.middle Q x), ?_, rfl⟩
    funext r o
    cases o with
    | inl y =>
      rw [expanded_left]
      exact (hf r y x).trans (congrFun (congrFun hx r) y)
    | inr a =>
      rw [expanded_right]
      change Q.part r (P.middle Q x a - P.middle Q x a) = 0
      rw [sub_self, map_zero]
  · intro x hx
    change f (x ∘ Sum.inl) = 0
    funext r y
    have e := congrFun (congrFun hx r) (.inl y)
    rw [expanded_left] at e
    simp only [force_middle P Q c x hx] at e
    exact (hf r y _).symm.trans e
  · intro x hx hz
    change x ∘ Sum.inl = 0 at hz
    funext u
    cases u with
    | inl z => exact congrFun hz z
    | inr a => rw [force_middle P Q c x hx, hz]; simp [middle]

end Relay.Ports
