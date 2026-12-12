import Rainbow.Spines
/-! General estimates from a cover on each spine. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

lemma count_same (sym : ∀ x y, c x y = c y x) (T : Finset V) (x : V) :
    (∑ y ∈ T, count T (fun z => y ≠ z ∧ c x z = c y z)) =
      ∑ z ∈ T, (nbr c T {c x z} z).card := by
  rw [swap_count T T (fun y z => y ≠ z ∧ c x z = c y z)]
  apply sum_congr rfl
  intro z _
  unfold count sel
  congr 1
  ext y
  simp only [mem_filter,mem_nbr,mem_singleton]
  rw [sym y z, ne_comm (a := y) (b := z),eq_comm (a := c x z)]

lemma row_palette {F : Finset C} (cap : ∀ i ∈ F, (nbr c T {i} x).card ≤ b) :
    (nbr c T F x).card ≤ F.card*b := by
  apply le_trans _ (card_biUnion_le_card_mul F (fun i => nbr c T {i} x) b cap)
  apply card_le_card
  intro y hy
  obtain ⟨a,e,d⟩ := mem_nbr.mp hy
  exact mem_biUnion.mpr ⟨_,d,mem_nbr.mpr ⟨a,e,mem_singleton_self _⟩⟩

end Rainbow.Book
