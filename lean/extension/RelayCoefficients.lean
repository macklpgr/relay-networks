import RelaySingle

/-! Flatten a joint expression by giving Qₛ Pⱼ x its own auxiliary variable. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)

abbrev Aux (R I Z : Type) := R × I × Z

def middle (x : Z → V) (a : Aux R I Z) := Q.part a.1 (P.part a.2.1 (x a.2.2))

variable [Fintype Z]

def evaluate (r : R) (c : I → Aux R I Z → ℚ) (x : Z → V) :=
  ∑ i, Q.part r (P.part i (∑ a, (c i a : F) • P.middle Q x a))

theorem evaluate_add (r : R) (c d : I → Aux R I Z → ℚ) (x : Z → V) [CharZero F] :
    P.evaluate Q r (c + d) x = P.evaluate Q r c x + P.evaluate Q r d x := by
  simp only [evaluate, Pi.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib, map_add]

theorem evaluate_sub (r : R) (c d : I → Aux R I Z → ℚ) (x : Z → V) [CharZero F] :
    P.evaluate Q r (c - d) x = P.evaluate Q r c x - P.evaluate Q r d x := by
  simp only [evaluate, Pi.sub_apply, Rat.cast_sub, sub_smul, Finset.sum_sub_distrib, map_sub]

theorem evaluate_scale (r : R) (q : ℚ) (c : I → Aux R I Z → ℚ) (x : Z → V) [CharZero F] :
    P.evaluate Q r (q • c) x = (q : F) • P.evaluate Q r c x := by
  simp only [evaluate, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_smul,
    ← Finset.smul_sum, map_smul]

theorem Paired.coefficients [CharZero F] {r : R} {f g : (Z → V) → V}
    (h : P.Paired Q B r f g) :
    ∃ c, (∀ x, P.evaluate Q r c x = f x) ∧ (∀ x, P.evaluate B r c x = g x) := by
  classical
  induction h with
  | leaf i s j z _ =>
    refine ⟨fun k a => if k = i then (if a = (s, j, z) then 1 else 0) else 0, ?_, ?_⟩
    all_goals
      intro x
      rw [evaluate, Fintype.sum_eq_single i]
      · rw [Fintype.sum_eq_single (s, j, z)]
        · simp [middle, branch]
        · intro a ha
          simp [ha]
      · intro k hk
        simp [hk]
  | zero => exact ⟨0, fun x => by simp [evaluate], fun x => by simp [evaluate]⟩
  | add _ _ ih ik =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := ik
    exact ⟨c + d, fun x => by rw [evaluate_add, hc, hd],
      fun x => by rw [evaluate_add, hc', hd']⟩
  | sub _ _ ih ik =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := ik
    exact ⟨c - d, fun x => by rw [evaluate_sub, hc, hd],
      fun x => by rw [evaluate_sub, hc', hd']⟩
  | scale q _ ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    exact ⟨q • c, fun x => by rw [evaluate_scale, hc],
      fun x => by rw [evaluate_scale, hc']⟩

end Relay.Ports
