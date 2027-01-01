import RelayIteration

/-! From a common word set to a product of distinct leaf images. -/

open Finset
open scoped Pointwise Classical
noncomputable section
namespace Relay

variable {α ι G J W : Type} [AddCommGroup G] [AddCommGroup J] [AddCommGroup W]
  [DecidableEq G] [DecidableEq J] [DecidableEq W]
variable [Fintype ι] [DecidableEq ι]

/-- Product of the full leaf images, with independent choices. -/
def leafProduct (Z : Finset α) (f : ι → α → G) :=
  Fintype.piFinset (fun i => Z.image (f i))

def contributions (f : ι → α → G) (x : ι → α) := fun i => f i (x i)

omit [AddCommGroup G] in
/-- Retaining word tuples retains distinct tuples after paying the individual fibre caps. -/
theorem product_density (Z : Finset α) (f : ι → α → G) (F : ι → ℕ)
    (T : Finset (ι → α)) (ht : ∀ x ∈ T, ∀ i, x i ∈ Z)
    (hf : ∀ i a, #(fibre (f i) Z a) ≤ F i) :
    T.image (contributions f) ⊆ leafProduct Z f ∧
      #T ≤ #(T.image (contributions f)) * ∏ i, F i := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ (ht x hx i)
  refine fibre_bound (contributions f) T _ (fun _ h => mem_image_of_mem _ h) ?_
  intro a
  have sub : fibre (contributions f) T a ⊆
      Fintype.piFinset (fun i => fibre (f i) Z (a i)) := by
    intro x hx
    obtain ⟨h, e⟩ := mem_filter.mp hx
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨ht x h i, congrFun e i⟩
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  exact prod_le_prod fun i _ => hf i _

theorem product_difference (Z : Finset α) (f : ι → α → G) (N : ι → ℕ)
    {D : ℕ} (h : ∀ i, #(Z.image (f i) - Z.image (f i)) ≤ D * N i) :
    #(leafProduct Z f - leafProduct Z f) ≤ D ^ Fintype.card ι * ∏ i, N i := by
  have sub : leafProduct Z f - leafProduct Z f ⊆
      Fintype.piFinset (fun i => Z.image (f i) - Z.image (f i)) := by
    intro y hy
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_sub.mp hy
    exact Fintype.mem_piFinset.mpr fun i =>
      sub_mem_sub (Fintype.mem_piFinset.mp hx i) (Fintype.mem_piFinset.mp hz i)
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  exact (prod_le_prod (s := univ) (fun i _ => h i)).trans_eq
    (by rw [prod_mul_distrib, prod_const, card_univ])

/-- J pays for the restriction on the original tuples and the slack in
the N and F caps together. The conclusion is relative to the distinct product. -/
theorem product_control (Z : Finset α) (f : ι → α → G) (N F : ι → ℕ)
    (T : Finset (ι → α)) {D J : ℕ}
    (ht : ∀ x ∈ T, ∀ i, x i ∈ Z)
    (hf : ∀ i a, #(fibre (f i) Z a) ≤ F i)
    (pos : ∀ i, 0 < F i)
    (hn : ∀ i, #(Z.image (f i)) ≤ N i)
    (hd : ∀ i, #(Z.image (f i) - Z.image (f i)) ≤ D * N i)
    (mass : (∏ i, N i * F i) ≤ J * #T) :
    T.image (contributions f) ⊆ leafProduct Z f ∧
    #(leafProduct Z f) ≤ J * #(T.image (contributions f)) ∧
    #(leafProduct Z f - leafProduct Z f) ≤
      (D ^ Fintype.card ι * J) * #(leafProduct Z f) := by
  obtain ⟨hs, ht'⟩ := product_density Z f F T ht hf
  have lower : (∏ i, N i) ≤ J * #(T.image (contributions f)) := by
    rw [prod_mul_distrib] at mass
    apply Nat.le_of_mul_le_mul_right _ (prod_pos (s := univ) (fun i _ => pos i))
    rw [mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ ht')
  refine ⟨hs, ?_, ?_⟩
  · rw [leafProduct, Fintype.card_piFinset]
    exact le_trans (prod_le_prod fun i _ => hn i) lower
  · rw [mul_assoc]
    exact (product_difference Z f N hd).trans (Nat.mul_le_mul_left _
      (lower.trans (Nat.mul_le_mul_left _ (card_le_card hs))))

end Relay
