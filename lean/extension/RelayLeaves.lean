import RelayRoutes

/-! Paired expressions in the sense of the joint-rank corollary of Section 5.
Only leaves with distinct relay indices are available. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] (P : Ports F V I) (Q B : Ports F V R)

/-- The same finite expression on both sides. The argument z may occur repeatedly. -/
inductive Paired (r : R) : ((Z → V) → V) → ((Z → V) → V) → Prop where
  | leaf (i : I) (s : R) (j : I) (z : Z) (h : r ≠ s) :
      Paired r (fun x => P.branch Q r i s (P.part j (x z)))
        (fun x => P.branch B r i s (P.part j (x z)))
  | zero : Paired r (fun _ => 0) (fun _ => 0)
  | add {f g f' g'} : Paired r f g → Paired r f' g' →
      Paired r (fun x => f x + f' x) (fun x => g x + g' x)
  | sub {f g f' g'} : Paired r f g → Paired r f' g' →
      Paired r (fun x => f x - f' x) (fun x => g x - g' x)
  | scale (q : ℚ) {f g} : Paired r f g →
      Paired r (fun x => (q : F) • f x) (fun x => (q : F) • g x)

namespace Paired
variable {P Q B} {r : R}

theorem sum {J : Type} (S : Finset J) {f g : J → (Z → V) → V}
    (h : ∀ j ∈ S, P.Paired Q B r (f j) (g j)) :
    P.Paired Q B r (fun x => ∑ j ∈ S, f j x) (fun x => ∑ j ∈ S, g j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (Z := Z) (P := P) (Q := Q) (B := B) (r := r))
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (h a (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (P Q B)

theorem full (i : I) (s : R) (z : Z) (h : r ≠ s) :
    P.Paired Q B r (fun x => P.branch Q r i s (x z))
      (fun x => P.branch B r i s (x z)) := by
  have a := sum Finset.univ (fun j _ => leaf (P := P) (Q := Q) (B := B) i s j z h)
  simpa only [← map_sum, P.total] using a

theorem otherSources (i : I) (s : R) (z : Z) :
    P.Paired Q B r (fun x => P.branch Q r i s (P.rest i (x z)))
      (fun x => P.branch B r i s (P.rest i (x z))) := by
  classical
  have pair (t : R) (h : r ≠ t) : P.Paired Q B r
      (fun x => P.branch Q r i t (P.rest i (x z)))
      (fun x => P.branch B r i t (P.rest i (x z))) := by
    simp only [rest_apply, map_sub]
    exact sub (full P Q B i t z h) (leaf i t i z h)
  by_cases h : r = s
  · subst s
    simp only [diagonal]
    exact sub zero (sum _ fun t ht => pair t (Ne.symm (Finset.mem_erase.mp ht).1))
  exact pair s h

variable {U O : Type} [Fintype U]

theorem mix_other (i : I) (s : R) (A : Matrix O U ℚ) (o : O) (z : U → Z) :
    P.Paired Q B r
      (fun x => P.branch Q r i s (P.rest i (mix F A (fun u => x (z u)) o)))
      (fun x => P.branch B r i s (P.rest i (mix F A (fun u => x (z u)) o))) := by
  simp only [mix_apply, map_sum, map_smul]
  exact sum _ fun u _ => scale (A o u) (otherSources P Q B i s (z u))

theorem mix_full (i : I) (s : R) (A : Matrix O U ℚ) (o : O) (z : U → Z) (h : r ≠ s) :
    P.Paired Q B r
      (fun x => P.branch Q r i s (mix F A (fun u => x (z u)) o))
      (fun x => P.branch B r i s (mix F A (fun u => x (z u)) o)) := by
  simp only [mix_apply, map_sum, map_smul]
  exact sum _ fun u _ => scale (A o u) (full P Q B i s (z u) h)

variable [Fintype O] [CharZero F] (C : R → I → Matrix O U ℚ) (D : R → I → Matrix U O ℚ)
  (hD : ∀ s i, C s i * D s i * C s i = C s i)

include hD in
theorem routes (i : I) (s : R) (o : O) :
    P.Paired Q B r (P.route Q C D r i s o) (P.route B C D r i s o) := by
  unfold route
  apply add
  · exact mix_other P Q B i s (C r i) o (fun u => (s, i, false, u))
  by_cases h : r = s
  · subst s
    simp only [kernelSlots, map_sub, mix_inner F (hD r i), sub_self, Pi.zero_apply, map_zero]
    exact zero
  simp only [kernelSlots, map_sub, ← mix_mul, Pi.sub_apply]
  exact sub (mix_full P Q B i s (C r i) o (fun u => (s, i, true, u)) h)
    (mix_full P Q B i s (C r i * (D s i * C s i)) o (fun u => (s, i, true, u)) h)

include hD in
theorem outputs (o : O) : P.Paired Q B r
    (fun z => P.residual Q C D z r o) (fun z => P.residual B C D z r o) := by
  simp only [residual_apply]
  exact sum _ fun i _ => sum _ fun s _ => routes P Q B C D hD i s o

end Paired

end Relay.Ports
