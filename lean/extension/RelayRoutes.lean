import RelayResidual

/-! Expansion of residual outputs and cancellation of their diagonal terms. -/

open Module LinearMap
noncomputable section
namespace Relay.Ports

variable {F V I R U O : Type} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype R] [Fintype U]
  (P : Ports F V I) (Q : Ports F V R) (C : R → I → Matrix O U ℚ)
  (D : R → I → Matrix U O ℚ) [Fintype O]

def branch (r : R) (i : I) (s : R) := Q.part r ∘ₗ P.part i ∘ₗ Q.part s

/-- The sum over the middle relay vanishes on the complementary sources. -/
theorem diagonal [DecidableEq R] (r : R) (i : I) (x : V) :
    P.branch Q r i r (P.rest i x) =
      0 - ∑ s ∈ Finset.univ.erase r, P.branch Q r i s (P.rest i x) := by
  apply eq_sub_iff_add_eq.mpr
  rw [Finset.add_sum_erase _ (fun s => P.branch Q r i s (P.rest i x)) (Finset.mem_univ r)]
  simp only [branch, comp_apply, ← map_sum, Q.total, part_rest, map_zero]

def kernelSlots (s : R) (i : I) (z : Slots R I U → V) :=
  let y := batch (F := F) s i true z
  y - mix F (D s i) (mix F (C s i) y)

def route (r : R) (i : I) (s : R) (o : O) (z : Slots R I U → V) :=
  P.branch Q r i s (P.rest i (mix F (C r i) (batch (F := F) s i false z) o)) +
  P.branch Q r i s (mix F (C r i) (kernelSlots (F := F) C D s i z) o)

omit [Fintype R] in
theorem mix_feed (r : R) (i : I) (s : R) (o : O) (z : Slots R I U → V) :
    mix F (C r i) (P.feed C D s i z) o =
      P.rest i (mix F (C r i) (batch (F := F) s i false z) o) +
        mix F (C r i) (kernelSlots (F := F) C D s i z) o := by
  rw [mix_map]
  exact congrFun (map_add (mix F (C r i))
    (fun u => P.rest i (z (s, i, false, u))) (kernelSlots (F := F) C D s i z)) o

theorem residual_apply (z : Slots R I U → V) (r : R) (o : O) :
    P.residual Q C D z r o = ∑ i, ∑ s, P.route Q C D r i s o z := by
  rw [residual, comp_apply, copies_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mix_map]
  simp only [generate_part, mix_apply, Finset.smul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [route, ← map_add, ← mix_feed]
  simp only [branch, comp_apply, mix_apply, map_sum, map_smul]

end Relay.Ports
