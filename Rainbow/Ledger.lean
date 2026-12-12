import Rainbow.GroupCosts
/-! Accounting for assigned incidences in the complete graph. -/
open Finset
namespace Rainbow.Gem
open Rainbow.Book Rainbow.Cuts
open scoped Classical
set_option linter.unusedSectionVars false
variable {k t h K : ℕ} {X Y I : Type*}
variable [Fintype X] [Fintype Y] [Fintype I] [LinearOrder X] [LinearOrder Y] [LinearOrder I]

noncomputable def due (D : X → ℕ) (n : ℕ) (x : X) :=
  price (fun z : X => z) x + (n - D x)

noncomputable def feesY (g : Y → I) (R : X → Y → Prop) (y : Y) :=
  inside g y + count univ (fun x => R x y)

noncomputable def splitPaint (p : X → Fin k) (q : I → Fin k) (d : Y → Fin k)
    (g : Y → I) (R : X → Y → Prop) (x y : X ⊕ Y) : Fin k :=
  Sum.elim (fun a => Sum.elim (fun b => p (min a b)) (fun b => if R a b then d b else p a) y)
    (fun a => Sum.elim (fun b => if R b a then d a else p b) (rightPaint g q d a) y) x

lemma symmetric (p : X → Fin k) (q : I → Fin k) (d : Y → Fin k) (g : Y → I)
    (R : X → Y → Prop) (x y : X ⊕ Y) :
    splitPaint p q d g R x y = splitPaint p q d g R y x := by
  cases x <;> cases y <;> simp only [splitPaint,Sum.elim_inl,Sum.elim_inr]
  · rw [min_comm]
  · exact right_sym _ _ _ _ _

lemma mixed_cost (p : X → Fin k) (d : Y → Fin k) (R : X → Y → Prop) (D : X → ℕ)
    (hd : ∀ x, count univ (R x) = D x) (j : Fin k) :
    (∑ x, ∑ y, if (if R x y then d y else p x) = j then 1 else 0) =
      bill univ (fun x => Fintype.card Y - D x) p j +
      bill univ (fun y => count univ (fun x => R x y)) d j := by
  let L (x : X) (y : Y) := if p x = j ∧ ¬R x y then 1 else 0
  let U (x : X) (y : Y) := if d y = j ∧ R x y then 1 else 0
  have e (x : X) (y : Y) : (if (if R x y then d y else p x) = j then 1 else 0)
      = L x y + U x y := by by_cases h : R x y <;> simp [h,L,U]
  simp_rw [e, sum_add_distrib]
  rw [sum_comm (f := U)]
  congr 1
  · apply sum_congr rfl
    intro x _
    by_cases eq : p x = j
    · simp only [if_pos eq,← hd]
      have diff : univ \ sel univ (R x) = sel univ (fun y => ¬ R x y) := by
        ext; simp [mem_sel]
      unfold count
      rw [← card_univ,← card_sdiff (subset_univ _),diff]
      unfold sel
      rw [card_filter]
      simp only [L,eq,true_and,if_true]
      apply sum_congr rfl
      intro y _
      by_cases h : R x y <;> simp [h]
    simp [L,eq]
  · apply sum_congr rfl
    intro y _
    by_cases eq : d y = j
    · simp only [if_pos eq]
      unfold count sel
      rw [card_filter]
      simp only [U,eq,true_and,if_true]
    simp [U,eq]

lemma bill_add (p : X → Fin k) (a b : X → ℕ) (j : Fin k) :
    bill univ (fun x => a x + b x) p j = bill univ a p j + bill univ b p j := by
  unfold bill
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x = j <;> simp [h]

lemma split_mass (p : X → Fin k) (q : I → Fin k) (d : Y → Fin k) (g : Y → I)
    (R : X → Y → Prop) (D : X → ℕ) (hd : ∀ x, count univ (R x) = D x) (j : Fin k) :
    mass (splitPaint p q d g R) univ {j} =
      2*(bill univ (outside g) q j + bill univ (due D (Fintype.card Y)) p j +
        bill univ (feesY g R) d j) := by
  rw [mass_eq]
  simp only [Fintype.sum_sum_type,sum_add_distrib]
  have a (x : X) (z : X) :
      hits j (splitPaint p q d g R) (.inl x) (.inl z) = hits j (fun x z => p (min x z)) x z := by
    simp [hits,splitPaint]
  have b (y : Y) (z : Y) :
      hits j (splitPaint p q d g R) (.inr y) (.inr z) = hits j (rightPaint g q d) y z := by
    simp [hits,splitPaint]
  have l' (x : X) (y : Y) :
      hits j (splitPaint p q d g R) (.inl x) (.inr y) = if (if R x y then d y else p x) = j then 1 else 0 := by
    simp [hits,splitPaint]
  have r' (y : Y) (x : X) :
      hits j (splitPaint p q d g R) (.inr y) (.inl x) = if (if R x y then d y else p x) = j then 1 else 0 := by
    simp [hits,splitPaint]
  simp_rw [a,b,l',r']
  rw [internal (fun x : X => x) p j,right_mass g q d j,
    sum_comm (s := (univ : Finset Y)) (t := (univ : Finset X))]
  rw [mixed_cost p d R D hd j]
  unfold due feesY
  rw [bill_add p, bill_add d]
  ring

lemma bill_sum (p : X → Fin k) (a : X → ℕ) :
    (∑ j, bill univ a p j) = ∑ x, a x := by
  unfold bill
  rw [sum_comm]
  simp

lemma ledger (g : Y → I) (R : X → Y → Prop) (D : X → ℕ)
    (hd : ∀ x, count univ (R x) = D x) :
    edges (Fintype.card (X ⊕ Y)) = (∑ i, outside g i) +
      (∑ x, due D (Fintype.card Y) x) + ∑ y, feesY g R y := by
  have tot : (∑ x, (Fintype.card Y - D x)) + (∑ x, D x) =
      Fintype.card X * Fintype.card Y := by
    rw [← sum_add_distrib]
    have z (x : X) : Fintype.card Y - D x + D x = Fintype.card Y := by
      rw [← hd]
      exact Nat.sub_add_cancel ((card_le_univ _) : count univ (R x) ≤ _)
    simp [z]
  have eq : (∑ x, D x) = ∑ y, count univ (fun x => R x y) := by
    simp_rw [← hd]
    exact swap_count _ _ R
  unfold due feesY
  rw [Fintype.card_sum,cross,sum_add_distrib,sum_add_distrib,total_price,← eq,← group_total g]
  omega
end Rainbow.Gem
