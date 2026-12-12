import Rainbow.DiamondStep
import Rainbow.Shift
import Mathlib.Data.Nat.Sqrt
/-! Sum the deletion costs and handle globally light vertices. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}
variable [Fintype C] {r : V → C} {a : ℕ}

/-- Local form with an inverse-size cost and a fixed cost. -/
lemma local_bound (H : Caps c S B b A) (P : Cover c S o 4) (I : Intersect c S o)
    (out : o ∉ B) (lim : Limited c S o b)
    (narrow : ∀ x ∈ S, (nbr c S {o} x).card * b ≤ A)
    (sub : T ⊆ S) (active : ∀ x ∈ T, ∃ i, Star c S b x i)
    (ht : 10000000*b < T.card) :
    ∃ w ∈ T, T.card*((nbr c T B w).card - 20000000000*(Nat.sqrt b+1)) ≤
      400000000000000000*A := by
  let a := T.card/10000000
  let s := A/a + (Nat.sqrt b+1)
  have ab : b ≤ a := by dsimp [a]; omega
  have pa := H.pos.trans ab
  have lo : 10000000*a ≤ T.card := Nat.mul_div_le _ _
  have hi : T.card ≤ 20000000*a := by dsimp [a] at pa ⊢; omega
  have au : A ≤ a*s := by
    have t : A < A/a*a+a := Nat.lt_div_mul_add pa
    unfold s
    rw [mul_add,mul_comm a (A/a),mul_add,mul_one]
    omega
  have sq : b ≤ s*s := (Nat.lt_succ_sqrt b).le.trans (Nat.mul_self_le_mul_self
    (show Nat.sqrt b+1 ≤ s from Nat.le_add_left _ _))
  obtain ⟨w,hw,l⟩ := delete_step (a := a) (s := s) ⟨H,P,I,out,lim,narrow,sub,active,lo,hi,ab,au,sq⟩
  refine ⟨w,hw,?_⟩
  calc
    _ ≤ (20000000*a)*(20000000000*(A/a)) := Nat.mul_le_mul hi (by
      dsimp [s] at l
      omega)
    _ ≤ _ := by linarith only [Nat.mul_div_le A a]

theorem diamond_bound (H : Caps c S B b A) (P : Cover c S o 4) (I : Intersect c S o)
    (out : o ∉ B) (lim : Limited c S o b)
    (narrow : ∀ x ∈ S, (nbr c S {o} x).card * b ≤ A)
    (room : S.card^2 ≤ b^3) :
    (mass c S B : ℝ) ≤ 200000000000000*(b:ℝ)^2 +
      800000000000000000*A*(1+Real.log S.card) := by
  let X := Bright c S b
  have sx : X ⊆ S := fun _ h => (mem_sel.mp h).1
  have few : (S \ X).card ≤ 93*b := by
    have h : S.card ≤ X.card + (2+(2*4+1)*(10*b)+b) :=
      bright_size H.sym P (Subset.refl S) lim b
    have := card_sdiff_add_card_eq_card sx
    have := H.pos
    omega
  have loss : mass c S B ≤ mass c X B + 5000*b^2 := by
    apply le_trans (mass_drop H.sym B sx)
    apply Nat.add_le_add_left
    have g := (times (S \ X) (24*b) (fun y hy =>
      small_row H P out (mem_sdiff.mp hy).1)).trans (Nat.mul_le_mul_right (24*b) few)
    linarith only [g,Nat.zero_le (b*b)]
  have co := shifted_harmonic H.sym X B (10000000*b) (400000000000000000*A)
    (20000000000*(Nat.sqrt b+1)) (by
      intro T sub ht
      exact local_bound H P I out lim narrow (sub.trans sx) (fun _ h => (mem_sel.mp (sub h)).2) ht)
  have upper : Real.log X.card ≤ Real.log S.card := by
    by_cases h : X.card = 0
    · rw [h,Nat.cast_zero,Real.log_zero]
      by_cases m : S.card = 0
      · simp [m]
      exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero m)
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
      (Nat.cast_le.mpr (card_le_card sx))
  have root : (Nat.sqrt b+1)*X.card ≤ 2*b^2 := by
    have f : Nat.sqrt b * S.card ≤ b^2 := by
      apply (Nat.mul_self_le_mul_self_iff).mp
      calc
        _ = Nat.sqrt b ^ 2 * S.card^2 := by ring
        _ ≤ b*b^3 := Nat.mul_le_mul (Nat.sqrt_le' _) room
        _ = _ := by ring
    have bp : 1 ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by simpa using H.pos)
    have h := Nat.mul_le_mul_right S.card bp
    apply le_trans (Nat.mul_le_mul_left _ (card_le_card sx))
    linarith only [f,h]
  have rr : ((Nat.sqrt b:ℝ)+1)*X.card ≤ 2*(b:ℝ)^2 := by exact_mod_cast root
  have ll : (mass c S B:ℝ) ≤ mass c X B + 5000*(b:ℝ)^2 := by exact_mod_cast loss
  push_cast at co
  linarith only [co,rr,ll,sq_nonneg (b:ℝ),
    mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg A)]
end Rainbow.Book
