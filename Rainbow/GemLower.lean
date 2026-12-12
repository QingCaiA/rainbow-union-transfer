import Rainbow.GemLayers
import Rainbow.Supply
import Rainbow.FanBudget
/-! Assembling the multi-scale estimate and forcing the square of the five-vertex path. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Gem
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}
variable [Fintype C] {r : V → C} {a : ℕ}

open Filter

noncomputable def coeff (q : ℕ) := 24*(width q*q) + 2*(width q*(5*q+16)+penalty q) + 1

private lemma product_bound {L : ℕ} (hb : 0 < b)
    (h : L^2*b ≤ 16*(width q*q)^2*n) (room : n^3 ≤ b^4) :
    n*L*(Nat.sqrt b+1) ≤ 8*(width q*q)*b^2 := by
  have f : 1 ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by simpa using hb)
  have sq : (Nat.sqrt b+1)^2 ≤ 4*b := by
    have g := Nat.pow_le_pow_left (show Nat.sqrt b+1 ≤ 2*Nat.sqrt b by omega) 2
    linarith only [g,Nat.sqrt_le' b]
  apply (Nat.mul_self_le_mul_self_iff).mp
  calc
    _ = n^2*L^2*(Nat.sqrt b+1)^2 := by ring
    _ ≤ n^2*L^2*(4*b) := Nat.mul_le_mul_left _ sq
    _ = 4*n^2*(L^2*b) := by ring
    _ ≤ 4*n^2*(16*(width q*q)^2*n) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by linarith only [Nat.mul_le_mul_left (64*(width q*q)^2) room]

/-- Small-colour mass bound from bounded lists on spines and incident edges. -/
theorem gem_bound (H : Caps c S B b A) (supply : Supply c S o q) (out : o ∉ B) (lim : Limited c S o b)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4) :
    mass c S B ≤ coeff q*b^2 := by
  obtain ⟨U,su,small,D,L,bd,short,old⟩ := layers H supply lim cap (Subset.refl S)
  obtain ⟨P⟩ := supply b
  let R (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∈ D x ∧ c x y ∈ D y
  let bad (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x
  let Z (x y : V) := (x ∈ U ∧ y ∈ nbr c S B x) ∨ (y ∈ S \ U ∧ bad x y)
  have both' : (∑ x ∈ S, count S (R x)) ≤ 24*(width q*q)*b^2 := by
    apply le_trans (both (Subset.refl S) D H.small short (Nat.lt_succ_sqrt b).le)
    linarith only [product_bound H.pos bd room]
  have loss : (∑ x ∈ S, count (S \ U) (bad x)) ≤ penalty q*b^2 := by
    have p := old
    apply Nat.le_of_mul_le_mul_left _ H.pos
    apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card+b by have := H.pos; omega)
    change b*(S.card+b)*(∑ x ∈ S, count (S \ U) (bad x)) ≤ _ at p
    linarith only [p,Nat.mul_le_mul_left (S.card*penalty q) size,Nat.zero_le (penalty q*b^4)]
  have endcost : (∑ x ∈ S, (if x ∈ U then (nbr c S B x).card else 0)) ≤
      width q*(5*q+16)*b^2 := by
    rw [sum_ite_mem,inter_eq_right.mpr su]
    apply le_trans (times U _ (fun x hx => small_row H P out lim (su hx)))
    exact (Nat.mul_le_mul_right _ small).trans (by ring_nf; exact le_rfl)
  have zz : (∑ x ∈ S, count S (Z x)) ≤ (width q*(5*q+16)+penalty q)*b^2 := by
    have step (x : V) : count S (Z x) ≤
        (if x ∈ U then (nbr c S B x).card else 0) + count (S \ U) (bad x) := by
      by_cases h : x ∈ U
      · rw [if_pos h]
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro y hy
        obtain ⟨_,u|v⟩ := mem_sel.mp hy
        · exact mem_union_left _ u.2
        · exact mem_union_right _ (mem_sel.mpr v)
      · rw [if_neg h,zero_add]
        exact card_le_card fun y hy => mem_sel.mpr
          ((mem_sel.mp hy).2.resolve_left (fun u => h u.1))
    apply le_trans (sum_le_sum (fun x _ => step x))
    rw [sum_add_distrib,add_mul]
    exact Nat.add_le_add endcost loss
  have step (x : V) (hx : x ∈ S) : (nbr c S B x).card ≤
      count S (R x) + (count S (Z x) + count S (fun y => Z y x)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨sy,ne,col⟩ := mem_nbr.mp hy
    have col' : c y x ∈ B := (H.sym x y) ▸ col
    by_cases i : x ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,.inl ⟨i,hy⟩⟩))
    by_cases j : y ∈ U
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inl ⟨j,mem_nbr.mpr ⟨hx,ne.symm,col'⟩⟩⟩))
    by_cases l : c x y ∈ D x
    · by_cases r' : c x y ∈ D y
      · exact mem_union_left _ (mem_sel.mpr ⟨sy,ne,col,l,r'⟩)
      rw [H.sym] at r'
      exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sy,
        .inr ⟨mem_sdiff.mpr ⟨hx,i⟩,ne.symm,col',r'⟩⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sy,
      .inr ⟨mem_sdiff.mpr ⟨sy,j⟩,ne,col,l⟩⟩))
  rw [mass_rows]
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,sum_add_distrib,← swap_count S S Z]
  unfold coeff
  linarith only [both',zz,Nat.zero_le (b^2)]

end Rainbow.Gem
