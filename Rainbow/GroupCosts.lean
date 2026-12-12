import Rainbow.Paired
/-! Vertex colours inside groups and group colours between groups. -/
open Finset
namespace Rainbow.Gem
open Rainbow.Book Rainbow.Cuts
open scoped Classical
set_option linter.unusedSectionVars false
variable {k t h K : ℕ} {X Y I : Type*}
variable [Fintype X] [Fintype Y] [Fintype I] [LinearOrder X] [LinearOrder Y] [LinearOrder I]

noncomputable def inside (g : Y → I) (y : Y) :=
  count univ (fun z => y < z ∧ g y = g z)

noncomputable def outside (g : Y → I) (i : I) :=
  ∑ y, ∑ z, if y < z ∧ g y ≠ g z ∧ min (g y) (g z) = i then 1 else 0

lemma inside_cap (g : Y → I) (y : Y) :
    inside g y + 1 ≤ count univ (fun z => g z = g y) := by
  let U := sel univ (fun z => y < z ∧ g y = g z)
  have fresh : y ∉ U := fun h => lt_irrefl _ (mem_sel.mp h).2.1
  change U.card + 1 ≤ _
  rw [← card_insert_of_not_mem fresh]
  apply card_le_card
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact mem_sel.mpr ⟨mem_univ _,rfl⟩
  exact mem_sel.mpr ⟨mem_univ _,(mem_sel.mp h).2.2.symm⟩

lemma outside_cap (g : Y → I) (i : I) :
    outside g i ≤ 2*count univ (fun z => g z = i)*Fintype.card Y := by
  apply le_trans (b := price g i)
  · unfold outside price
    apply sum_le_sum
    intro y _
    apply sum_le_sum
    intro z _
    split
    · rename_i e
      rw [if_pos ⟨e.1,e.2.2⟩]
    exact Nat.zero_le _
  convert price_cap g i using 1
  unfold count sel
  congr 3
  ext y
  simp

noncomputable def rightPaint (g : Y → I) (q : I → Fin k) (d : Y → Fin k) (y z : Y) :=
  if g y = g z then d (min y z) else q (min (g y) (g z))

lemma right_sym (g : Y → I) (q : I → Fin k) (d : Y → Fin k) (y z : Y) :
    rightPaint g q d y z = rightPaint g q d z y := by
  simp only [rightPaint,min_comm z y,min_comm (g z) (g y),eq_comm (a := g z) (b := g y)]

lemma sum_outside (g : Y → I) (q : I → Fin k) (j : Fin k) :
    bill univ (outside g) q j =
      ∑ y, ∑ z, if y < z ∧ g y ≠ g z ∧ q (min (g y) (g z)) = j then 1 else 0 := by
  unfold bill outside
  have e (i : I) (f : Y → Y → ℕ) :
      (if q i = j then ∑ y, ∑ z, f y z else 0) =
      ∑ y, ∑ z, if q i = j then f y z else 0 := by
    by_cases h : q i = j <;> simp [h]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (min (g y) (g z))]
  · by_cases e : q (min (g y) (g z)) = j <;> simp [e]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

lemma sum_inside (g : Y → I) (d : Y → Fin k) (j : Fin k) :
    bill univ (inside g) d j =
      ∑ y, ∑ z, if y < z ∧ g y = g z ∧ d y = j then 1 else 0 := by
  apply sum_congr rfl
  intro y _
  by_cases e : d y = j
  · simp only [e,if_true,and_true,inside,count,sel,card_filter]
    congr 1
    funext z
    split <;> rename_i h <;> simp [h]
  simp [e]

lemma right_mass (g : Y → I) (q : I → Fin k) (d : Y → Fin k) (j : Fin k) :
    (∑ y, ∑ z, hits j (rightPaint g q d) y z) =
      2*(bill univ (outside g) q j + bill univ (inside g) d j) := by
  let f (y z : Y) := if rightPaint g q d y z = j then 1 else 0
  have e (y z : Y) : hits j (rightPaint g q d) y z = if y ≠ z then f y z else 0 := by
    by_cases h : y = z <;> simp [hits,f,h]
  simp_rw [e]
  rw [twice_forward f (by intro y z; unfold f; rw [right_sym g q d y z]),sum_outside,sum_inside]
  congr 1
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  by_cases h : y < z
  · by_cases u : g y = g z <;> simp [h,f,rightPaint,min_eq_left h.le,u]
  simp [h]

lemma group_total (g : Y → I) :
    (∑ i, outside g i) + (∑ y, inside g y) = edges (Fintype.card Y) := by
  have z := right_mass g (fun _ => (0 : Fin 1)) (fun _ => 0) 0
  have h := internal (fun y : Y => y) (fun _ => (0 : Fin 1)) 0
  have same : rightPaint g (fun _ => (0 : Fin 1)) (fun _ => 0) = fun _ _ => 0 := by
    funext _ _; exact Subsingleton.elim _ _
  rw [same] at z
  simp only [bill,ite_true] at z h
  rw [total_price] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (z.symm.trans h)

end Rainbow.Gem
