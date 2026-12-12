import Rainbow.BookGraph
/-! Greedy packing gives short covers on all spines. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

lemma extend {f : Fin t → V} (p : ∀ i, Page c x y (f i))
    (d : ∀ i j, i ≠ j → Disjoint (inks c x y (f i)) (inks c x y (f j)))
    (u : Page c x y v) (g : ∀ i, Disjoint (inks c x y v) (inks c x y (f i))) :
    Pack c x y (t+1) := by
  let k : Fin (t+1) → V := Fin.cases v f
  refine ⟨k,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact u
    | succ j => simpa [k] using p j
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun h => (h rfl).elim
  · rename_i j; intro _; simpa [k] using g j
  · rename_i i; intro _; simpa [k] using (g i).symm
  · rename_i i j
    intro h
    simpa [k] using d i j (fun eq => h (congrArg Fin.succ eq))

lemma transversal (bad : ¬ Pack c x y t) :
    ∃ L : Finset C, L.card ≤ 2*(t-1) ∧ ∀ v, Page c x y v → c x v ∈ L ∨ c y v ∈ L := by
  induction t with
  | zero => exact (bad ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩).elim
  | succ t ih =>
    by_cases h : Pack c x y t
    · obtain ⟨f,p,d⟩ := h
      let F := fun i => inks c x y (f i)
      refine ⟨univ.biUnion F,?_,?_⟩
      · apply le_trans (card_biUnion_le_card_mul univ F 2 (fun i _ => by
          simp [F,inks,(p i).diff]))
        simp [mul_comm]
      · intro v hv
        by_contra! n'
        apply bad
        refine extend p d hv (fun i => disjoint_left.mpr ?_)
        intro a ha e
        have u : a ∈ univ.biUnion F := mem_biUnion.mpr ⟨i,mem_univ _,e⟩
        simp only [inks,mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact n'.1 u
        · exact n'.2 u
    obtain ⟨L,b',g⟩ := ih h
    exact ⟨L,by omega,g⟩

end Rainbow.Book
