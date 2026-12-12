import Rainbow.DiamondBound
import Rainbow.GemLower
import Rainbow.Roots

/-! Bounds in a host with one colour declared unusable. -/
open Finset
namespace Rainbow.Union
open Book
variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
  {c : V → V → C} {S T : Finset V} {B : Finset C} {o : C} {b A q t : ℕ}

theorem diamond_damage (H : Caps c S B b A) (out : o ∉ B)
    (room : S.card^2 ≤ b^3) (bad : ¬ Safe c S {o} univ (adj 2)) :
    (mass c S B : ℝ) ≤ 200000000000096*(b:ℝ)^2 +
      800000000000000000*A*(1+Real.log S.card) := by
  obtain ⟨P⟩ := diamond_lists H.sym bad
  let T := S.filter fun x => (nbr c S {o} x).card*b ≤ A
  have sub : T ⊆ S := filter_subset _ _
  have narrow (x) (hx : x ∈ T) : (nbr c T {o} x).card*b ≤ A :=
    (Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ sub))).trans (mem_filter.mp hx).2
  have lim : Limited c T o b := by
    intro x hx
    apply Nat.le_of_mul_le_mul_right _ H.pos
    exact (narrow x hx).trans (by rw [← sq];exact H.sq)
  have few : (S \ T).card ≤ 2*b := by
    by_cases zero : A = 0
    · have h : T = S := by
        apply filter_true_of_mem
        intro x hx
        have g := degree_bound H.sym hx (H.all o)
        rw [zero] at g
        rw [Nat.eq_zero_of_le_zero g,zero_mul,zero]
      simp [h]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero zero)
    have low := below (S \ T) A (f := fun x => (nbr c S {o} x).card*b)
      (fun x hx => (not_le.mp fun u => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,u⟩)).le)
    rw [← sum_mul] at low
    have u := (total_rows (Subset.refl S) (show S \ T ⊆ S from sdiff_subset) _).trans (H.all o)
    linarith only [low,Nat.mul_le_mul_right b u]
  have drop := mass_drop H.sym B sub
  have lost := (times (S \ T) (24*b) (fun x hx => small_row H P out (mem_sdiff.mp hx).1)).trans
    (Nat.mul_le_mul_right _ few)
  have cost : (mass c S B : ℝ) ≤ mass c T B + 96*(b:ℝ)^2 := by
    exact_mod_cast (show mass c S B ≤ mass c T B + 96*b^2 by linarith only [drop,lost])
  have no : ¬ Safe c T {o} univ (adj 2) := fun p => bad (p.mono sub)
  obtain ⟨Q⟩ := diamond_lists H.sym no
  have d := diamond_bound (H.sub sub Subset.rfl) Q (no_two H.sym no) out lim narrow
    ((Nat.pow_le_pow_left (card_le_card sub) _).trans room)
  linarith only [cost,d,mul_le_mul_of_nonneg_left (logCard_mono sub) (Nat.cast_nonneg A)]

theorem medium_damage (H : Caps c S B b A) (out : o ∉ B)
    (cap : S.card ≤ A) (size : A*S.card ≤ b^3) (room : S.card^3 ≤ b^4)
    (supply : ∀ T ⊆ S, Gem.Supply c T o q) :
    mass c S B ≤ (Gem.coeff q+4)*b^2 := by
  let T := S.filter fun x => (nbr c S {o} x).card ≤ b
  have sub : T ⊆ S := filter_subset _ _
  have lim : Limited c T o b := fun _ hx =>
    (card_le_card (filter_subset_filter _ sub)).trans (mem_filter.mp hx).2
  have total := cap_many H Subset.rfl (show S \ T ⊆ S from sdiff_subset) o (m := b)
    (fun x hx => (not_le.mp fun u => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,u⟩)).le)
  have h : (S \ T).card*S.card ≤ 2*b^2 := by
    apply Nat.le_of_mul_le_mul_right _ H.pos
    linarith only [Nat.mul_le_mul_right S.card total,size]
  have d := Gem.gem_bound (H.sub sub Subset.rfl) (supply T sub) out lim
    ((card_le_card sub).trans cap) ((Nat.mul_le_mul_left _ (card_le_card sub)).trans size)
    ((Nat.pow_le_pow_left (card_le_card sub) _).trans room)
  have cost := times (S \ T) S.card (f := fun x => (nbr c S B x).card)
    (fun _ _ => card_filter_le ..)
  linarith only [mass_drop H.sym B sub,h,cost,d]

end Rainbow.Union
