import Rainbow.Shield
import Rainbow.Rectangle
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
open Finset
namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

variable [Fintype X] [LinearOrder X] [Fintype I] [LinearOrder I]

noncomputable def price (g : X → I) (i : I) : ℕ :=
  ∑ x, ∑ y, if x < y ∧ min (g x) (g y) = i then 1 else 0

noncomputable def bill (U : Finset I) (m : I → ℕ) (p : I → Fin k) (j : Fin k) :=
  ∑ x ∈ U, if p x = j then m x else 0

noncomputable def hits {V : Type*} [DecidableEq V] (j : Fin k) (c : V → V → Fin k) (x y : V) :=
  if x ≠ y ∧ c x y = j then 1 else 0

lemma mass_eq {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → Fin k) (j : Fin k) :
    mass c univ {j} = ∑ x, ∑ y, hits j c x y := by
  simp only [mass,pairs,card_filter,sum_product,mem_singleton,hits]

lemma twice_forward (f : X → X → ℕ) (sym : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, if x ≠ y then f x y else 0) =
      2*(∑ x, ∑ y, if x < y then f x y else 0) := by
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with h'|h'|h'
  · simp [h',ne_of_lt h',not_lt_of_ge h'.le]
  · simp [h']
  · simp [h',ne_of_gt h',not_lt_of_ge h'.le,sym x y]

lemma internal (g : X → I) (p : I → Fin k) (j : Fin k) :
    (∑ x, ∑ y, hits j (fun a b => p (min (g a) (g b))) x y) =
      2 * bill univ (price g) p j := by
  let f (x y : X) := if p (min (g x) (g y)) = j then 1 else 0
  have eq (x y : X) : hits j (fun a b => p (min (g a) (g b))) x y =
      if x ≠ y then f x y else 0 := by
    unfold hits f
    by_cases h : x = y <;> simp [h]
  simp_rw [eq]
  rw [twice_forward f (by intro x y; simp [f,min_comm])]
  congr 1
  unfold bill price
  have e (i : I) : (if p i = j then (∑ x, ∑ y, if x < y ∧ min (g x) (g y) = i then 1 else 0) else 0) =
      ∑ x, ∑ y, if p i = j then (if x < y ∧ min (g x) (g y) = i then 1 else 0) else 0 := by
    by_cases h : p i = j <;> simp [h]
  simp_rw [e]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (min (g x) (g y))]
  · by_cases a : x < y <;> simp [f,a]
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

lemma total_price (g : X → I) :
    (∑ i, price g i) = edges (Fintype.card X) := by
  have e : (∑ i, price g i) = ∑ x : X, ∑ y : X, if x < y then 1 else 0 := by
    unfold price
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    by_cases h : x < y <;> simp [h]
  have a := twice_forward (fun _ _ : X => 1) (fun _ _ => rfl)
  have b : (∑ x : X, ∑ y : X, if x ≠ y then 1 else 0) + Fintype.card X =
      Fintype.card X * Fintype.card X := by
    have t' : (∑ x : X, ∑ y : X, if x = y then 1 else 0) = Fintype.card X := by simp
    conv_lhs => rhs; rw [← t']
    simp only [← sum_add_distrib]
    have q (x y : X) : (if x ≠ y then 1 else 0) + (if x = y then 1 else 0) = 1 := by
      by_cases h : x = y <;> simp [h]
    simp only [q,sum_const,card_univ,smul_eq_mul,mul_one]
  dsimp only at a
  rw [e]
  have := twice (Fintype.card X)
  omega

lemma price_cap (g : X → I) (i : I) :
    price g i ≤ 2*(univ.filter fun x => g x = i).card*Fintype.card X := by
  let f (x : X) := if g x = i then 1 else 0
  have sub : price g i ≤ ∑ x : X, ∑ y : X, (f x + f y) := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    split
    · rename_i h
      have a : g x = i ∨ g y = i := by
        rcases min_choice (g x) (g y) with p|p
        · exact .inl (p.symm.trans h.2)
        exact .inr (p.symm.trans h.2)
      rcases a with h|h <;> simp [f,h]
    · exact Nat.zero_le _
  apply sub.trans
  have nf : (∑ x, f x) = (univ.filter fun x => g x = i).card := by simp [f]
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,nf]
  exact le_of_eq (by ring)

lemma star_price (x : X) : price (fun x : X => x) x =
    (univ.filter fun y => x < y).card := by
  unfold price
  rw [sum_eq_single x]
  · rw [card_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : x < y
    · simp [h,min_eq_left h.le]
    · simp [h]
  · intro y _ ne
    apply sum_eq_zero
    intro z _
    by_cases h : y < z
    · simp [h,min_eq_left h.le,ne]
    · simp [h]
  · simp
end Rainbow.Book
