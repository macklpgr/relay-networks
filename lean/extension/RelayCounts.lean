import RelayGrowth

/-! Finite comparison after simultaneous selection. The aggregate may sum one
independent family of slots for each output coordinate. The restricted tuples
are counted before passage to distinct contributions. -/

open Finset
open scoped Pointwise Classical
noncomputable section
namespace Relay

variable {α ι G J W : Type} [AddCommGroup G] [AddCommGroup J] [AddCommGroup W]
  [DecidableEq G] [DecidableEq J] [DecidableEq W]
variable [Fintype ι] [DecidableEq ι]

/-- Data needed before selecting a common set of words. -/
structure Extraction (E : Finset α) (f : ι → α → G) (N F : ι → ℕ) (K : ℕ → ℕ) : Prop where
  nonempty : E.Nonempty
  size : ∀ i, #E ≤ N i * F i
  cap : ∀ i a, #(fibre (f i) E a) ≤ F i
  probe : ∀ t < Fintype.card ι, ∀ X ⊆ E, #E ≤ wordLoss K t * #X →
    ∀ i, Available X (f i) (N i) (F i) (K t)

/-- Loss relative to one projected image after independent addition.
D is the leaf difference loss, b covers density and the restricted-image ratio. -/
def sumLoss (D k b : ℕ) := (D ^ k * b) ^ 3 * b * b

variable {U : Type} {E : Finset α} {f : ι → α → G} {N F : ι → ℕ} {K : ℕ → ℕ}

/-- Bounds for an output on T. None is a bound on the fibres of the paired
output over one entry. Those are deduced from the selected leaf sets. -/
structure Comparison (Z : Finset α) (f : ι → α → G) (N F : ι → ℕ)
    (D : ℕ) (T : Finset U) (out : U → J) (π σ : J →+ W) (d e : ℕ) where
  S : Finset (ι → α)
  add : (ι → G) →+ J
  b : ℕ
  m : ℕ
  n : ℕ
  L : ℕ
  M : ℕ
  loss : ℕ
  supported : ∀ s ∈ S, ∀ i, s i ∈ Z
  nonempty : S.Nonempty
  mass : (∏ i, N i * F i) ≤ b * #S
  first : #((S.image (contributions f)).image add) ≤
    b * #(((leafProduct Z f).image add).image π)
  second : #((S.image (contributions f)).image add) ≤
    b * #(((leafProduct Z f).image add).image σ)
  cover : T.image out ⊆ m • (leafProduct Z f).image add - n • (leafProduct Z f).image add
  cost : (sumLoss D (Fintype.card ι) b) ^ (m + 1 + n) * sumLoss D (Fintype.card ι) b ≤ loss
  scale : loss ^ 4 < L
  many : L ^ M ≤ loss * #T
  image_left : #((T.image out).image π) ≤ loss * L ^ d
  image_right : #((T.image out).image σ) ≤ loss * L ^ e
  input_left : ∀ w, #(fibre (π ∘ out) T w) * L ^ d ≤ loss * L ^ M
  input_right : ∀ w, #(fibre (σ ∘ out) T w) * L ^ e ≤ loss * L ^ M

/-- A single Z works for every subsequent comparison meeting the finite bounds. -/
theorem Extraction.select (a : Extraction E f N F K) :
    ∃ Z ⊆ E, #E ≤ wordLoss K (Fintype.card ι) * #Z ∧
      ∀ (T : Finset U) (out : U → J) (π σ : J →+ W) (d e : ℕ),
        Comparison Z f N F (diffLoss K (Fintype.card ι)) T out π σ d e → d = e := by
  obtain ⟨Z, hz, hsize, hgood⟩ := simultaneous E f N F K univ a.nonempty
    (fun i _ => a.size i) (fun t ht X hx hX i _ =>
      a.probe t (by rwa [card_univ] at ht) X hx hX i)
  rw [card_univ] at hsize hgood
  refine ⟨Z, hz, hsize, ?_⟩
  intro T out π σ d e c
  have cap (i : ι) (v : G) : #(fibre (f i) Z v) ≤ F i :=
    (card_le_card (filter_subset_filter _ hz)).trans (a.cap i v)
  have pos (i : ι) : 0 < F i :=
    Nat.pos_of_mul_pos_left ((card_pos.mpr a.nonempty).trans_le (a.size i))
  obtain ⟨sub, dense, diff⟩ := product_control Z f N F c.S c.supported cap pos
    (fun i => (hgood i (mem_univ i)).1) (fun i => (hgood i (mem_univ i)).2) c.mass
  have sn := c.nonempty.image (contributions f)
  have h := independent_difference c.add _ _ sub sn dense diff
  let A := (leafProduct Z f).image c.add
  let k := sumLoss (diffLoss K (Fintype.card ι)) (Fintype.card ι) c.b
  have bound (p : J →+ W)
      (hp : #((c.S.image (contributions f)).image c.add) ≤ c.b * #(A.image p)) (w : W) :
      #(fibre p (T.image out) w) ≤ c.loss := by
    have b : #(A - A) ≤ k * #(A.image p) := by
      unfold k sumLoss
      rw [mul_assoc _ c.b (#(A.image p))]
      exact h.trans (Nat.mul_le_mul_left _ hp)
    exact (growth_fibre p A _ ((sn.mono sub).image c.add) b c.cover w).trans c.cost
  exact equal_ranks c.scale c.many
    (show ProbeBounds T out π c.L c.loss c.M d from
      ⟨c.image_left, c.input_left, bound π c.first⟩)
    (show ProbeBounds T out σ c.L c.loss c.M e from
      ⟨c.image_right, c.input_right, bound σ c.second⟩)

#print axioms Extraction.select
end Relay
