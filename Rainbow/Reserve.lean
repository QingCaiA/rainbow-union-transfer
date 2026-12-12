import Rainbow.Slots

/-! Pay for group and vertex stars while protecting the small entries and
retaining a positive floor for the primary allocation. -/

open Finset
namespace Rainbow.Gem
open Book Cuts
variable {X I : Type*} [Fintype X] [LinearOrder X] [Fintype I] [LinearOrder I]
    {k h K M : ℕ}

private lemma group_cost (hk : 1 ≤ k) (big : 64*k ≤ K)
    (room : h*K*K ≤ Fintype.card X * Fintype.card X) (nx : 2*K ≤ Fintype.card X)
    (m : X → ℕ) (lo : ∀ x, price (fun x : X => x) x + K ≤ m x) :
    k*(12*h*K) ≤ ∑ x, m x := by
  have paid : edges (Fintype.card X) ≤ ∑ x, m x := by
    rw [← total_price (fun x : X => x)]
    exact sum_le_sum fun x _ => (Nat.le_add_right _ _).trans (lo x)
  have n : 2 ≤ Fintype.card X := by omega
  have a := Nat.mul_le_mul_left (Fintype.card X) n
  have b := twice (Fintype.card X)
  have quarter : 4*(k*(12*h*K)) ≤ Fintype.card X * Fintype.card X := by
    apply le_trans _ room
    linarith only [Nat.mul_le_mul_right (h*K) big,Nat.zero_le (k*h*K)]
  omega

private lemma vertex_cost (big : 64*k ≤ K) (m : X → ℕ)
    (lo : ∀ x, price (fun x : X => x) x + K ≤ m x)
    (hi : ∀ x, m x ≤ price (fun x : X => x) x + 3*K)
    {R : ℕ} (ready : k*(3*K) ≤ R)
    (U : Finset X) (up : ∀ x ∈ U, ∀ y, x < y → y ∈ U) (x : X) (hx : x ∈ U) :
    k*m x ≤ (∑ y ∈ U, m y) + R := by
  have sub : univ.filter (fun y => x < y) ⊆ U :=
    fun _ g => up x hx _ (mem_filter.mp g).2
  have cap : m x ≤ U.card + 3*K := by
    have upper := hi x
    rw [star_price] at upper
    have := card_le_card sub
    omega
  have floor : U.card*K ≤ ∑ y ∈ U, m y :=
    below U _ fun y _ => (Nat.le_add_left _ _).trans (lo y)
  apply (Nat.mul_le_mul_left k cap).trans
  rw [mul_add,mul_comm k U.card]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ (by omega : k ≤ K)).trans floor) ready

/-- First hold the small entries in full and a floor of 2h in all
remaining entries. The two star-payment steps spend only free cash. -/
theorem reserve (hk : 1 ≤ k) (big : 64*k ≤ K) (fat : 64*h ≤ K)
    (room : h*K*K ≤ Fintype.card X * Fintype.card X) (nx : 2*K ≤ Fintype.card X)
    (w : Money k) (out : I → ℕ) (bound : ∀ i, out i ≤ 12*h*K)
    (m : X → ℕ) (lo : ∀ x, price (fun x : X => x) x + K ≤ m x)
    (hi : ∀ x, m x ≤ price (fun x : X => x) x + 3*K)
    (tot : (∑ j, w j) = (∑ i, out i) + (∑ x, m x) + M + ∑ j, tiny w (2*h) j)
    (large : K*K ≤ M) :
    ∃ (p : X → Fin k) (q : I → Fin k) (w' : Money k),
      (∀ j, w' j = 0 ∨ 2*h ≤ w' j) ∧ (∑ j, w' j) = M ∧
      ∀ j, w j = bill univ out q j + bill univ m p j + (w' j + tiny w (2*h) j) := by
  let keep (j : Fin k) := if w j < 2*h then 0 else 2*h
  let free (j : Fin k) := w j - (keep j + tiny w (2*h) j)
  let hold := ∑ j, keep j
  let R := M - hold
  have parts (j : Fin k) : w j = free j + keep j + tiny w (2*h) j := by
    unfold free keep tiny
    split <;> omega
  have hold_le : hold ≤ k*(2*h) := by
    simpa [hold] using (times (univ : Finset (Fin k)) (2*h) (f := keep)
      (fun j _ => by unfold keep; split <;> omega))
  have cap : hold + k*(3*K) ≤ M := by
    apply le_trans _ large
    apply (Nat.add_le_add_right hold_le _).trans
    rw [← mul_add]
    have e := Nat.mul_le_mul_left k (show 2*h+3*K ≤ 4*K by omega)
    exact e.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
  have total : (∑ j, free j) = (∑ i, out i) + ((∑ x, m x) + R) := by
    have h' := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => parts j)
    rw [sum_add_distrib,sum_add_distrib] at h'
    rw [tot] at h'
    unfold R hold at *
    omega
  have ok (Z : Finset I) (i : I) : k*out i ≤ (∑ z ∈ Z, out z) + ((∑ x, m x) + R) := by
    have e := (Nat.mul_le_mul_left k (bound i)).trans (group_cost hk big room nx m lo)
    omega
  obtain ⟨q,c,eq,spent'⟩ :=
    pay hk out free univ (by simp) total (fun Z _ i _ => ok Z i)
  obtain ⟨p,v,amt,used⟩ :=
    pay hk m c univ (by simp) eq (vertex_cost big m lo hi (by unfold R; omega))
  refine ⟨p,q,fun j => v j + keep j,?_,?_,?_⟩
  · intro j
    have e := spent' j
    rw [used] at e
    by_cases small : w j < 2*h
    · have z : free j = 0 := by simp [free,keep,tiny,small]
      left
      simp only [keep,if_pos small]
      omega
    right
    simp [keep,small]
  · rw [sum_add_distrib,amt]
    change R + hold = M
    exact Nat.sub_add_cancel (by omega)
  intro j
  have e := parts j
  rw [spent',used] at e
  dsimp only
  omega

end Rainbow.Gem
