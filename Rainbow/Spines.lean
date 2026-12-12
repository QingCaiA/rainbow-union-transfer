import Rainbow.Counts
import Mathlib.Data.Finset.Max

/-! Covers on spines and incidence estimates. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
noncomputable def sel {I : Type*} (U : Finset I) (f : I → Prop) := U.filter f
lemma mem_sel {I : Type*} {U : Finset I} {f : I → Prop} {x : I} :
    x ∈ sel U f ↔ x ∈ U ∧ f x := mem_filter

noncomputable abbrev count {I : Type*} (U : Finset I) (f : I → Prop) :=
  (sel U f).card

section
variable {I J : Type*} {U : Finset I} {Z : Finset J} {f g : I → Prop}

lemma all_count (U : Finset I) {f : I → Prop} (h : ∀ i ∈ U, f i) :
    count U f = U.card := by unfold count sel; rw [filter_true_of_mem h]

lemma smaller (h : ∀ i ∈ U, f i → g i) : count U f ≤ count U g :=
  card_le_card (fun _ hi => mem_sel.mpr ⟨(mem_sel.mp hi).1,
    h _ (mem_sel.mp hi).1 (mem_sel.mp hi).2⟩)

lemma split_count (f g : I → Prop) (h : ∀ i ∈ U, f i ∨ g i) :
    U.card ≤ count U f + count U g := by
  apply le_trans _ (card_union_le (sel U f) (sel U g))
  exact card_le_card fun i hi => mem_union.mpr ((h i hi).imp
    (fun a => mem_sel.mpr ⟨hi,a⟩) (fun a => mem_sel.mpr ⟨hi,a⟩))

lemma swap_count (U : Finset I) (Z : Finset J) (f : I → J → Prop) :
    (∑ i ∈ U, count Z (f i)) = ∑ j ∈ Z, count U (fun i => f i j) := by
  simp only [count,sel,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

lemma times (U : Finset I) (d : ℕ) {f : I → ℕ} (h : ∀ i ∈ U, f i ≤ d) :
    ∑ i ∈ U, f i ≤ U.card * d := (sum_le_sum h).trans (by simp)

lemma below (U : Finset I) (d : ℕ) {f : I → ℕ} (h : ∀ i ∈ U, d ≤ f i) :
    U.card * d ≤ ∑ i ∈ U, f i := by simpa using sum_le_sum h

lemma by_label [DecidableEq J] (U : Finset I) (F : Finset J) (p : I → Prop) (r : I → J) (d : ℕ)
    (hit : ∀ i ∈ U, p i → r i ∈ F)
    (cap : ∀ j ∈ F, count U (fun i => p i ∧ r i = j) ≤ d) :
    count U p ≤ F.card*d := by
  let G := fun j => sel U fun i => p i ∧ r i = j
  have h : sel U p ⊆ F.biUnion G := by
    intro i hi
    obtain ⟨a,b'⟩ := mem_sel.mp hi
    exact mem_biUnion.mpr ⟨_,hit i a b',mem_sel.mpr ⟨a,b',rfl⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans (times F d cap))

lemma freq_sum (U : Finset I) (D : I → Finset C) (F : Finset C)
    (cap : ∀ i ∈ U, (D i).card ≤ q) :
    (∑ j ∈ F, count U (fun i => j ∈ D i)) ≤ U.card*q := by
  rw [swap_count F U (fun j i => j ∈ D i)]
  apply times
  intro i hi
  exact (card_le_card (show sel F (fun j => j ∈ D i) ⊆ D i from
    fun _ h => (mem_sel.mp h).2)).trans (cap i hi)

noncomputable def popular (U : Finset I) (D : I → Finset C) (a : ℕ) :=
  (U.biUnion D).filter fun j => a < count U (fun i => j ∈ D i)

lemma mem_pop {D : I → Finset C} {a : ℕ} {j : C} :
    j ∈ popular U D a ↔ a < count U (fun i => j ∈ D i) := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  exact mem_biUnion.mpr ⟨i,mem_sel.mp hi⟩

lemma pop_bound (U : Finset I) (D : I → Finset C) (a : ℕ)
    (cap : ∀ i ∈ U, (D i).card ≤ q) :
    (popular U D a).card*(a+1) ≤ U.card*q :=
  (below _ _ (fun _ h => mem_pop.mp h)).trans (freq_sum U D _ cap)
end

lemma total_rows (sub : T ⊆ S) (sub' : W ⊆ S) (F : Finset C) :
    (∑ v ∈ W, (nbr c T F v).card) ≤ mass c S F := by
  rw [mass_rows]
  exact (sum_le_sum (fun _ _ => card_le_card (filter_subset_filter _ sub))).trans
    (sum_le_sum_of_subset sub')

/-- A two-sided restriction by bounded lists. -/
lemma both (sub : T ⊆ S)
    (D : V → Finset C) (small : ∀ i ∈ B, mass c S {i} ≤ 2*A)
    (short : ∀ x ∈ T, (D x).card ≤ q) (hs : A ≤ s*s) :
    (∑ x ∈ T, count T (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∈ D x ∧ c x y ∈ D y))
      ≤ 3*T.card*q*s := by
  let F := popular T D s
  have hf : F.card*s ≤ T.card*q := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
    (pop_bound T D s short)
  have many := (total_rows (c := c) sub sub (B ∩ F)).trans
    (mass_bound c S _ A (fun i hi => small i (mem_inter.mp hi).1))
  have top : (B ∩ F).card * (2*A) ≤ 2*(T.card*q)*s := by
    calc
      _ ≤ F.card * (2*(s*s)) :=
        Nat.mul_le_mul (card_le_card inter_subset_right) (Nat.mul_le_mul_left _ hs)
      _ = 2*(F.card*s)*s := by ring
      _ ≤ _ := by gcongr
  let R (x y : V) := c x y ∈ D x ∧ c x y ∈ D y ∧ c x y ∉ F
  have low : (∑ x ∈ T, count T (R x)) ≤ T.card*(q*s) := by
    apply times
    intro x hx
    apply le_trans _ (Nat.mul_le_mul_right s (short x hx))
    apply by_label T (D x) (R x) (c x) _ (fun _ _ h => h.1)
    intro j _
    by_cases h : j ∈ F
    · have emp : sel T (fun y => R x y ∧ c x y = j) = ∅ := by
        ext y
        simp only [mem_sel,Finset.not_mem_empty,iff_false]
        rintro ⟨_,⟨_,_,a⟩,rfl⟩
        exact a h
      simp [count,emp]
    · apply le_trans _ (le_of_not_gt (mt mem_pop.mpr h))
      apply smaller
      rintro y _ ⟨⟨_,m',_⟩,rfl⟩
      exact m'
  have step (x : V) :
      count T (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∈ D x ∧ c x y ∈ D y) ≤
        (nbr c T (B ∩ F) x).card + count T (R x) := by
    refine le_trans (card_le_card ?_) (card_union_le _ (sel T (R x)))
    intro y hy
    obtain ⟨hy,ne,u,a,d⟩ := mem_sel.mp hy
    by_cases p : c x y ∈ F
    · exact mem_union_left _ (mem_nbr.mpr ⟨hy,ne,mem_inter.mpr ⟨u,p⟩⟩)
    · exact mem_union_right _ (mem_sel.mpr ⟨hy,a,d,p⟩)
  apply le_trans (sum_le_sum (fun i _ => step i))
  rw [sum_add_distrib]
  linarith only [many.trans top,low]

end Rainbow.Book
