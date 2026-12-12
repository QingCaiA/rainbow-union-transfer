import Rainbow.SpineDegree
/-! Large stars restrict the colours seen by external vertices. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

variable {r : V → C} {a : ℕ}

def Star (c : V → V → C) (T : Finset V) (a : ℕ) (v : V) (i : C) :=
  10*a < (nbr c T {i} v).card

noncomputable def Bright (c : V → V → C) (T : Finset V) (a : ℕ) :=
  sel T fun v => ∃ i, Star c T a v i

lemma cap_many (H : Caps c S B b A) (sub : T ⊆ S) (sub' : W ⊆ S) (i : C)
    (h : ∀ v ∈ W, m ≤ (nbr c T {i} v).card) : W.card*m ≤ 2*A :=
  (below W _ h).trans ((total_rows sub sub' _).trans (H.all i))

lemma star_fiber (H : Caps c S B b A) (sub : T ⊆ S) (sub' : W ⊆ S)
    (large : ∀ v ∈ W, Star c T a v (r v)) (pa : 0 < a) (ha : A ≤ a*s) (i : C) :
    count W (fun v => r v = i) ≤ s := by
  let U := sel W fun v => r v = i
  have u : U ⊆ S := fun _ h => sub' (mem_sel.mp h).1
  have d := cap_many H sub u i (m := 2*a) (by
    intro v hv
    obtain ⟨hw,eq⟩ := mem_sel.mp hv
    rw [← eq]
    have h := large v hw
    unfold Star at h
    omega)
  change U.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ pa
  linarith only [d,ha]

lemma not_small (H : Caps c S B b A) (hv : v ∈ S) (sub : T ⊆ S) {i : C}
    (big : b < (nbr c T {i} v).card) : i ∉ B := fun h =>
  not_le_of_gt big ((card_le_card (filter_subset_filter _ sub)).trans
    (degree_bound H.sym hv (H.small _ h)))

end Rainbow.Book
